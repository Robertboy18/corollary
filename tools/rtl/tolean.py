#!/usr/bin/env python3
"""Translate a Yosys netlist into Lean definitions.

    tolean.py JSON MODULE NAMESPACE LEANFILE [write:NAMESPACE:FILE | use:NAMESPACE:IMPORT]

Yosys turns a module of the Verilog into a netlist: cells such as adders and multiplexers on whole
words, and flip-flops. This script reads the netlist as JSON, after the pass `proc`, and writes one
Lean definition on bit vectors for each cell. The structure `Regs` has a field for each flip-flop,
and `In` has one for each input of the module and for each output of a submodule. `next` is what the
flip-flops hold after a clock without reset, and the definitions `out_*` are the outputs of the module
and the inputs of its submodules. Constant don't-care bits (x) become 0, and the script prints how
many there were. `check_smt.py` proves the result equal to what Yosys itself says the netlist does.

With `write:` the two structures go into a file of their own, and with `use:` they come from such a
file. That's how the three state machines, which are one module with three numbers, share them.
"""
import json, re, sys

path, top, ns, outp = sys.argv[1:5]
types = sys.argv[5] if len(sys.argv) > 5 else None   # "write:<ns>:<file>" or "use:<ns>:<import>"
mod = json.load(open(path))["modules"][top]
cells = mod["cells"]
ident = lambda s: re.sub(r"\W+", "_", s).strip("_")
src = {}          # bit id -> (lean expression of the word, index)
widths = {}
xbits = 0

ins, regs = [], []
for p, v in mod["ports"].items():
    if v["direction"] == "input" and p not in ("clk", "rst_n"):
        ins.append((p, len(v["bits"])))
        for i, b in enumerate(v["bits"]): src[b] = (f"i.{p}", i, len(v["bits"]))
public = {}
for name, v in mod["netnames"].items():
    if not v.get("hide_name"): public.setdefault(tuple(map(str, v["bits"])), name)

sub_out = []
order = []
for cname, c in cells.items():
    t = c["type"]
    if not t.startswith("$") or t.startswith("$paramod"):
        inst = ident(cname)
        for port, bits in c["connections"].items():
            if c["port_directions"][port] == "output":
                f = f"{inst}_{port}"
                ins.append((f, len(bits)))
                for i, b in enumerate(bits): src[b] = (f"i.{f}", i, len(bits))
            elif port not in ("clk", "rst_n"):
                sub_out.append((f"{inst}_{port}", bits))
    elif t in ("$adff", "$dff"):
        q = c["connections"]["Q"]
        name = ident(public[tuple(map(str, q))]) if tuple(map(str, q)) in public else ident(cname)
        name = {"imem_addr": "pc"}.get(name, name)
        regs.append((name, len(q), c["connections"]["D"], c["parameters"].get("ARST_VALUE")))
        for i, b in enumerate(q): src[b] = (f"r.{name}", i, len(q))
used = set()
for cname, c in cells.items():
    if c["type"].startswith("$") and not c["type"].startswith("$paramod") and "ff" not in c["type"]:
        y = c["connections"]["Y"]
        nm = public.get(tuple(map(str, y)))
        lean = "w_" + ident(nm) if nm else "n" + re.sub(r"\D", "", cname.split("$")[-1])
        while lean in used: lean += "_"
        used.add(lean)
        c["lean"] = lean
        for i, b in enumerate(y): src[b] = (f"({lean} i r)", i, len(y))

def word(bits):
    """A list of bits as a Lean expression. Bit 0 comes first."""
    global xbits
    parts, k = [], 0
    while k < len(bits):
        b = bits[k]
        if isinstance(b, str):
            j, val = k, 0
            while j < len(bits) and isinstance(bits[j], str):
                if bits[j] == "1": val |= 1 << (j - k)
                elif bits[j] != "0": xbits += 1
                j += 1
            parts.append((f"({val}#{j-k})", j - k))
        else:
            w, lo, full = src[b]
            j = k
            while j < len(bits) and not isinstance(bits[j], str) and src[bits[j]][0] == w and src[bits[j]][1] == lo + j - k: j += 1
            n = j - k
            parts.append((w if (lo == 0 and n == full) else f"({w}.extractLsb' {lo} {n})", n))
        k = j
    if len(parts) == 1: return parts[0][0]
    return "(" + " ++ ".join(p for p, _ in reversed(parts)) + ")"

def ext(e, w, to, signed):
    """An expression of width `w` made as wide as `to`, with its sign or with zeros."""
    if w == to: return e
    if to < w: return f"({e}.extractLsb' 0 {to})"
    return f"({e}.signExtend {to})" if signed else f"({e}.setWidth {to})"

def P(c, k): return int(c["parameters"][k], 2) if set(c["parameters"][k]) <= set("01") else c["parameters"][k]
bit = lambda p: f"(if {p} then 1#1 else 0#1)"

def expr(c):
    """What a cell computes, as a Lean expression."""
    t, cn = c["type"], c["connections"]
    A = word(cn["A"]); wa = len(cn["A"]); wy = len(cn["Y"])
    sa = "A_SIGNED" in c["parameters"] and P(c, "A_SIGNED")
    if t == "$mux": return f"if {word(cn['S'])} = 1#1 then {word(cn['B'])} else {A}"
    if t == "$pmux":
        s, B = cn["S"], cn["B"]; e = A
        for k in reversed(range(len(s))): e = f"if {word([s[k]])} = 1#1 then {word(B[k*wy:(k+1)*wy])} else ({e})"
        return e
    if t in ("$reduce_or", "$reduce_bool"): return ext(bit(f"{A} ≠ 0#{wa}"), 1, wy, 0)
    if t == "$reduce_and": return ext(bit(f"{A} = {2**wa-1}#{wa}"), 1, wy, 0)
    if t == "$logic_not": return ext(bit(f"{A} = 0#{wa}"), 1, wy, 0)
    if t == "$not": return f"~~~{ext(A, wa, wy, sa)}"
    if t == "$neg": return f"-{ext(A, wa, wy, sa)}"
    B = word(cn["B"]); wb = len(cn["B"]); sb = P(c, "B_SIGNED"); s = sa and sb
    if t in ("$and", "$or", "$xor"):
        return f"{ext(A, wa, wy, s)} {dict(zip(('$and','$or','$xor'),('&&&','|||','^^^')))[t]} {ext(B, wb, wy, s)}"
    if t in ("$add", "$sub"):
        return f"{ext(A, wa, wy, s)} {'+' if t == '$add' else '-'} {ext(B, wb, wy, s)}"
    if t in ("$eq", "$ne", "$lt", "$le", "$gt", "$ge"):
        assert not s or t in ("$eq", "$ne"), "signed comparison"
        w = max(wa, wb); a, b = ext(A, wa, w, s), ext(B, wb, w, s)
        op = {"$eq": f"{a} = {b}", "$ne": f"{a} ≠ {b}", "$lt": f"{a} < {b}", "$le": f"{a} ≤ {b}", "$gt": f"{b} < {a}", "$ge": f"{b} ≤ {a}"}[t]
        return ext(bit(op), 1, wy, 0)
    if t == "$logic_and": return ext(bit(f"{A} ≠ 0#{wa} ∧ {B} ≠ 0#{wb}"), 1, wy, 0)
    if t == "$logic_or": return ext(bit(f"{A} ≠ 0#{wa} ∨ {B} ≠ 0#{wb}"), 1, wy, 0)
    if t in ("$shl", "$shr", "$shift", "$shiftx"):
        w = max(wa, wy); a = ext(A, wa, w, sa)
        if t == "$shl": e = f"({a} <<< {B})"
        elif t == "$shr": e = f"({a} >>> {B})"
        elif sb: e = f"(if {B}.extractLsb' {wb-1} 1 = 1#1 then {a} <<< (-{B}) else {a} >>> {B})"
        else: e = f"({a} >>> {B})"
        return ext(e, w, wy, 0)
    raise SystemExit("cell type " + t)

# The header has one line for the title and one for the text, because check_smt.py reads the file line by line.
WHAT = {"corollary_sm": f"State machine {ns[-1]}", "corollary_fifo": "A FIFO", "corollary_host_spi": "The SPI port of the host",
        "tt_um_robertboy18_corollary": "The top module"}
def header(title, text): return [f"/-! # {title} -/", f"/-! {text} -/", ""]
HEAD = header(WHAT.get(top, f"`{top}`") + " as a netlist",
    f"This is the module `{top}` of the Verilog as Yosys sees it, written by `tools/rtl/tolean.py`. Each cell of the netlist is one definition on "
    "bit vectors. `next` is what the flip-flops hold after a clock, and the definitions that begin with `out_` are the outputs and what goes "
    "into submodules. CI writes this file again from the Verilog and demands the same bytes.")
T = ["/-- What comes in: the inputs of the module, and what its submodules put out. -/", "structure In where"] + [f"  {n} : BitVec {w}" for n, w in ins]
T += ["", "/-- The flip-flops. -/", "structure Regs where"] + [f"  {n} : BitVec {w}" for n, w, _, _ in regs] + [""]
L = [f"-- Generated by tolean.py from {path}, module {top}.", "import Std.Tactic.BVDecide", "import Rtl.Attr"]
if types:
    kind, tns, tfile = types.split(":")
    if kind == "write":
        share = header("The inputs and registers of a state machine",
            f"The chip has three copies of the module `{top}`, which differ only in their number. They share these two structures, written by "
            "`tools/rtl/tolean.py`. The netlists themselves are in files of their own.")
        open(tfile, "w").write("\n".join([f"-- Generated by tolean.py from {path}, module {top}.", ""] + share + [f"namespace {tns}", ""] + T + [f"end {tns}", ""]))
        L.append("import " + ".".join(tfile[:-5].split("/")[-2:]))
    else: L.append("import " + tfile)
    L += ["set_option linter.all false", ""] + HEAD + [f"namespace {ns}", f"open {tns}", ""]
else:
    L += ["set_option linter.all false", ""] + HEAD + [f"namespace {ns}", ""] + T
# topological order
names = []
state = {}
owner = {}
for c in cells.values():
    if "lean" in c:
        for b in c["connections"]["Y"]: owner[b] = c
sys.setrecursionlimit(20000)
def visit(c):
    """Write the definition of a cell after those of the cells that it reads."""
    st = state.get(id(c))
    if st == 2: return
    assert st != 1, "combinational loop"
    state[id(c)] = 1
    for p, bits in c["connections"].items():
        if p != "Y":
            for b in bits:
                if not isinstance(b, str) and b in owner: visit(owner[b])
    state[id(c)] = 2
    L.append(f"@[rtl_net] def {c['lean']} (i : In) (r : Regs) : BitVec {len(c['connections']['Y'])} := {expr(c)}")
    names.append(c["lean"])
for c in cells.values():
    if "lean" in c: visit(c)
L += ["", "/-- What the flip-flops hold after one clock without reset. -/", "@[rtl_net] def next (i : In) (r : Regs) : Regs where"]
L += [f"  {n} := {word(d)}" for n, _, d, _ in regs]
outs = [(p, v["bits"]) for p, v in mod["ports"].items() if v["direction"] == "output"] + sub_out
L += [""]
for p, bits in outs: L.append(f"@[rtl_net] def out_{p} (i : In) (r : Regs) : BitVec {len(bits)} := {word(bits)}")
L += ["", "/-- What the flip-flops hold during reset. -/", "def reset : Regs where"]
L += [f"  {n} := {int(a,2) if a else 0}#{w}" for n, w, _, a in regs]
L += ["", f"end {ns}", ""]
open(outp, "w").write("\n".join(L))
print(path, "inputs", len(ins), "registers", len(regs), "cells", len(names), "x bits set to 0:", xbits)
