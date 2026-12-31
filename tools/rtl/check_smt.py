#!/usr/bin/env python3
"""Do the Lean netlists from tolean.py match Yosys’s SMT-LIB export?

    check_smt.py YOSYS Z3 JSON MODULE LEANFILE [TYPESFILE]

tolean.py is our own translation of a Yosys netlist to Lean. If it had a mistake, the theorems would
be about another circuit, so its output is checked here against a translation that isn't ours. Yosys
reads the JSON netlist, replaces every bit that the Verilog leaves open by a free variable
(`setundef -anyseq`) and writes the module in SMT-LIB, the common input language of solvers such as
Z3. This script reads the Lean text back, writes it in SMT-LIB too, with the meaning that Lean gives
to the operations on `BitVec`, and asks Z3 whether the next value of a register, an output or a
reset value can ever differ. Before that, the submodules are cut out and their pins become ports, as
in tolean.py.

What there is to compare comes from the netlist and not from the Lean text. The text must have
exactly the outputs, inputs and registers of the module, with their widths, and no line that this
script can't read. So a definition that is missing in the text is an error.
"""
import json, os, re, subprocess, sys, tempfile

yosys, z3, jpath, top, leanf = sys.argv[1:6]
typesf = sys.argv[6] if len(sys.argv) > 6 else leanf
ident = lambda s: re.sub(r"\W+", "_", s).strip("_")

# --- the original: cut the submodules out, then let Yosys write SMT-LIB
d = json.load(open(jpath)); mod = d["modules"][top]
for cname in [c for c, v in mod["cells"].items() if not v["type"].startswith("$") or v["type"].startswith("$paramod")]:
    c = mod["cells"].pop(cname)
    for port, bits in c["connections"].items():
        if port in ("clk", "rst_n"): continue
        out = c["port_directions"][port] == "output"
        mod["ports"][f"CUT_{ident(cname)}_{port}"] = {"direction": "input" if out else "output", "bits": bits}
wanted = {k: sorted((ident(p.removeprefix("CUT_")), len(v["bits"])) for p, v in mod["ports"].items()
                    if v["direction"] == k and p not in ("clk", "rst_n")) for k in ("input", "output")}
flops = sorted(tuple(c["connections"]["Q"]) for c in mod["cells"].values() if "ff" in c["type"])
d["modules"] = {top: mod}
W = tempfile.mkdtemp(); json.dump(d, open(f"{W}/m.json", "w"))
open(f"{W}/m.ys", "w").write(f"read_json m.json\nhierarchy -top {top}\nasync2sync\ndffunmap\nsetundef -anyseq\nwrite_smt2 -wires m.smt2\n")
subprocess.run([yosys, "-q", "m.ys"], cwd=W, check=True)
gold = open(f"{W}/m.smt2").read()
M = top
free = sum(int(m[1]) for m in re.finditer(r"^; yosys-smt2-anyseq \S+ (\d+)", gold, re.M))
sort = {}
for m in re.finditer(r"^\(define-fun \|" + re.escape(M) + r"_n ([^|]+)\| \(\(state \|[^|]*\|\)\) (Bool|\(_ BitVec (\d+)\))", gold, re.M):
    sort[m[1]] = 0 if m[2] == "Bool" else int(m[3])
# In Yosys's text every function has the state as its only argument. We drop the argument, and give each register a second function,
# `@next`, for its value after a clock without reset, which comes from the transition relation.
flat = lambda t: re.sub(r"\((\|[^|]*\|) (?:next_)?state\)", r"\1", t)
defs = {}
for m in re.finditer(r"^\((declare-fun|define-fun) \|(" + re.escape(M) + r"(?:#\d+|_n [^|]+))\| \((?:\(state )?\|[^|]*\|\)?\) (Bool|\(_ BitVec \d+\))(?: (.*))?\)(?: ; .*)?$", gold, re.M):
    defs[m[2]] = (m[3], flat(m[4]) if m[1] == "define-fun" else None)
trans = {m[2]: flat(m[1]) for m in re.finditer(r"^  \(= (.*) \(\|([^|]*)\| next_state\)\)", gold, re.M)}
later = {}
def after(name):
    """Write down `name@next`, and everything it depends on first. Nothing happens for an input or a
    free bit, since these don't change."""
    if name in later or name == f"{M}_n rst_n" or (defs[name][1] is None and name not in trans): return
    later[name] = None
    if name in trans: later[name] = trans[name]
    else:
        for r in re.findall(r"\|([^|]+)\|", defs[name][1]): after(r)
        later[name] = re.sub(r"\|([^|]+)\|", lambda r: f"|{r[1]}@next|" if r[1] in later else r[0], defs[name][1])
    order.append(name)
order = []
gold = "\n".join(f"(declare-fun |{n}| () {t})" if e is None else f"(define-fun |{n}| () {t} {e})" for n, (t, e) in defs.items())
def gsig(name, st):
    """Yosys's side of a comparison: a signal by its name, now (`st` = "s") or after the clock
    ("t")."""
    e = f"|{M}_n {name}|"
    if st == "t": after(f"{M}_n {name}"); e = f"|{M}_n {name}@next|"
    return f"(ite {e} #b1 #b0)" if sort[name] == 0 else e
byident = {}
for n in sort: byident.setdefault(ident(n), []).append(n)

# --- the Lean text
TOK = re.compile(r"\s*(\d+#\d+|\d+|\.extractLsb'|\.setWidth|\.signExtend|~~~|&&&|\|\|\||\^\^\^|<<<|>>>|\+\+|[ir]\.\w+|\w+|[()+\-=≠<≤∧∨])")
BIN = {"<<<": 75, ">>>": 75, "+": 65, "-": 65, "++": 65, "&&&": 60, "^^^": 58, "|||": 55, "=": 50, "≠": 50, "<": 50, "≤": 50, "∧": 35, "∨": 30}
width, field = {}, {}
def zext(e, w, to): return e if w == to else f"((_ zero_extend {to - w}) {e})" if to > w else f"((_ extract {to - 1} 0) {e})"
class P:
    """Reads an expression of the Lean text and writes it in SMT-LIB. `expr`, `unary`, `atom` and
    `binop` return the SMT-LIB text and the width, which is "prop" for a condition. `BIN` says how
    strongly the operators bind in Lean."""
    def __init__(s, text):
        s.t, k = [], 0
        text = text.strip()
        while k < len(text):
            m = TOK.match(text, k); assert m, text[k:k + 40]
            s.t.append(m[1]); k = m.end()
        s.k = 0
    def peek(s): return s.t[s.k] if s.k < len(s.t) else None
    def next(s): s.k += 1; return s.t[s.k - 1]
    def expect(s, x): y = s.next(); assert x == y, (x, y)
    def expr(s, prec=0):
        """An expression whose operators all bind more strongly than `prec`."""
        a = s.unary()
        while s.peek() in BIN and BIN[s.peek()] > prec:
            op = s.next(); b = s.expr(BIN[op] if op not in "∧∨" else BIN[op] - 1); a = s.binop(op, a, b)
        return a
    def unary(s):
        """A complement, a negation, an `if`, or an atom with the operations behind it that take or
        extend bits."""
        x = s.peek()
        if x == "~~~": s.next(); e, w = s.unary(); return f"(bvnot {e})", w
        if x == "-": s.next(); e, w = s.unary(); return f"(bvneg {e})", w
        if x == "if":
            s.next(); c, w = s.expr(); assert w == "prop"; s.expect("then"); a, wa = s.expr(); s.expect("else"); b, wb = s.expr()
            assert wa == wb; return f"(ite {c} {a} {b})", wa
        e, w = s.atom()
        while s.peek() in (".extractLsb'", ".setWidth", ".signExtend"):
            op = s.next(); n = int(s.next())
            if op == ".extractLsb'": l = int(s.next()); e, w = f"((_ extract {n + l - 1} {n}) {zext(e, w, max(w, n + l))})", l
            elif op == ".setWidth": e, w = zext(e, w, n), n
            else: assert n >= w; e, w = f"((_ sign_extend {n - w}) {e})", n
        return e, w
    def atom(s):
        """A constant, an input, a register, another definition, or an expression in parentheses."""
        x = s.next()
        if x == "(":
            if re.fullmatch(r"\w+", s.peek()) and s.t[s.k + 1:s.k + 4] == ["i", "r", ")"]:
                n = s.next(); s.k += 3; return f"|L {n}|", width[n]
            e = s.expr(); s.expect(")"); return e
        if "#" in x: v, w = map(int, x.split("#")); assert v < 2 ** w; return f"(_ bv{v} {w})", w
        assert x[:2] in ("i.", "r."), x
        return f"|{x}|", field[x]
    def binop(s, op, a, b):
        """Two operands with an operator between them."""
        (x, w), (y, v) = a, b
        if op in ("∧", "∨"): assert w == v == "prop"; return f"({'and' if op == '∧' else 'or'} {x} {y})", "prop"
        if op == "++": return f"(concat {x} {y})", w + v
        if op in ("<<<", ">>>"):
            m = max(w, v); return zext(f"({'bvshl' if op == '<<<' else 'bvlshr'} {zext(x, w, m)} {zext(y, v, m)})", m, w), w
        assert w == v, (op, w, v)
        if op in ("=", "≠", "<", "≤"):
            e = f"({ {'=': '=', '≠': 'distinct', '<': 'bvult', '≤': 'bvule'}[op] } {x} {y})"; return e, "prop"
        return f"({ {'+': 'bvadd', '-': 'bvsub', '&&&': 'bvand', '|||': 'bvor', '^^^': 'bvxor'}[op] } {x} {y})", w
def parse(t):
    """The SMT-LIB text and the width of a whole expression."""
    p = P(t); e = p.expr(); assert p.k == len(p.t), p.t[p.k:]; return e

text = open(leanf).read(); types = open(typesf).read()
# A comment ends on its line and has no other comment in it. Lean's comments nest, so `/-! a -/ def x := 1 /- b -/` is a definition for
# Lean, and one that opens twice and closes once goes on in the next line.
LINE = re.compile(r"""--\ Generated\ by\ tolean\.py\ .* | import\ [\w.]+ | set_option\ linter\.all\ false | (?:namespace|open|end)\ [\w.]+ |
  structure\ (?:In|Regs)\ where | \ \ \w+\ :\ BitVec\ \d+ | \ \ \w+\ :=\ .* | /-[-!]\ (?:(?!/-|-/).)*\ -/ | def\ reset\ :\ Regs\ where |
  @\[rtl_net\]\ def\ next\ \(i\ :\ In\)\ \(r\ :\ Regs\)\ :\ Regs\ where |
  @\[rtl_net\]\ def\ \w+\ \(i\ :\ In\)\ \(r\ :\ Regs\)\ :\ BitVec\ \d+\ :=\ .* |""", re.X)
def same(what, got, want):
    """End with an error if the text and the module don't have the same inputs, outputs or
    registers."""
    if got != want: sys.exit(f"{os.path.basename(leanf)}: the {what} of the text and of {top} differ: {sorted(set(got) ^ set(want))[:8]}")
for f, t in {leanf: text, typesf: types}.items():
    for l in t.split("\n"):
        if not LINE.fullmatch(l): sys.exit(f"{os.path.basename(f)}: unread line: {l[:120]}")
def struct(name, src): return [(m[1], int(m[2])) for m in re.finditer(r"^  (\w+) : BitVec (\d+)$", re.search(rf"structure {name} where\n((?:  .*\n)*)", src)[1], re.M)]
In, Regs = struct("In", types), struct("Regs", types)
def find(n, w, cut=False):
    """The name in Yosys's text of the signal with this name and width, or None."""
    c = [x for x in byident.get(("CUT_" if cut else "") + n, []) if max(sort[x], 1) == w]
    return c[0] if c else None
same("inputs", sorted(In), wanted["input"])
q, reg = [], {}
for n, w in In:
    g = find(n, w) if find(n, w) in mod["ports"] else find(n, w, True)
    assert g, ("input", n); field["i." + n] = w; q.append(f"(define-fun |i.{n}| () (_ BitVec {w}) {gsig(g, 's')})")
for n, w in Regs:
    g = find({"pc": "imem_addr"}.get(n, n), w) or find(n, w); assert g, ("register", n)
    reg[n] = g; field["r." + n] = w; q.append(f"(define-fun |r.{n}| () (_ BitVec {w}) {gsig(g, 's')})")
same("registers", sorted(tuple(mod["netnames"][g]["bits"]) for g in reg.values()), flops)
outs = []
for m in re.finditer(r"^@\[rtl_net\] def (\w+) \(i : In\) \(r : Regs\) : BitVec (\d+) := (.*)$", text, re.M):
    e, w = parse(m[3]); assert w == int(m[2]), (m[1], w, m[2])
    width[m[1]] = w; q.append(f"(define-fun |L {m[1]}| () (_ BitVec {w}) {e})")
    if m[1].startswith("out_"): outs.append((m[1], w))
same("outputs", sorted((n[4:], w) for n, w in outs), wanted["output"])
fields = lambda head: re.findall(r"^  (\w+) := (.*)$", re.search(re.escape(head) + r"\n((?:  .*\n)*)", text)[1], re.M)
goals = []
for n, t in fields("@[rtl_net] def next (i : In) (r : Regs) : Regs where"): goals.append(("next " + n, "run", gsig(reg[n], "t"), parse(t)[0]))
for n, w in outs:
    g = find(n[4:], w) if find(n[4:], w) in mod["ports"] else find(n[4:], w, True)
    assert g, ("output", n); goals.append(("output " + n[4:], "run", gsig(g, "s"), f"|L {n}|"))
for n, t in fields("def reset : Regs where"): goals.append(("reset " + n, "rst", gsig(reg[n], "s"), parse(t)[0]))
assert len([g for g in goals if g[0].startswith("next")]) == len(Regs) == len([g for g in goals if g[0].startswith("reset")])
nexts = "\n".join(f"(define-fun |{n}@next| () {defs[n][0]} {later[n]})" for n in order)
smt = "(set-logic QF_BV)\n" + gold + "\n" + nexts + "\n" + "\n".join(q) + "\n"
for name, mode, g, l in goals:
    rst = f"(assert |{M}_n rst_n|)" if mode == "run" else f"(assert (not |{M}_n rst_n|))"
    smt += f"(push) {rst} (assert (distinct {g} {l})) (check-sat) (pop)\n"
open(f"{W}/q.smt2", "w").write(smt)
r = subprocess.run([z3, "-T:1500", f"{W}/q.smt2"], capture_output=True, text=True).stdout.split("\n")
r = [x for x in r if x.strip()]
bad = [(g[0], x) for g, x in zip(goals, r) if x != "unsat"] + ([("solver", r[len(goals):][:3])] if len(r) != len(goals) else [])
print(f"{os.path.basename(leanf)}: {len(Regs)} next values, {len(outs)} outputs, {len(Regs)} reset values against {top}, {free} free don't-care bits:",
      "all equal" if not bad else f"DIFFERENT {bad[:8]} ({len(bad)})")
sys.exit(bool(bad))
