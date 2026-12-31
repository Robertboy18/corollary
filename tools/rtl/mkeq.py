#!/usr/bin/env python3
"""Generate proofs that each RTL state machine matches its spec.

    mkeq.py NETLIST NAMESPACE NUMBER LEANFILE FIELD...

NETLIST is a file from `tolean.py`, such as `Sm0.lean`, and NUMBER is the number of the machine in it.
Each FIELD is a register or an output, and gets one theorem: the netlist gives it the same value as
`Rtl/Spec.lean`, whatever the inputs and the registers hold. The hypotheses of the proof are the nets
on which the field depends, its cone, and `bv_decide` does the rest. `regs` stands for all registers
and `outs` for all outputs.
"""
import re, sys
src, ns, sid, out = sys.argv[1:5]; want = sys.argv[5:]
text = open(src).read()
defs = {}; order = []
for m in re.finditer(r"^@\[rtl_net\] def (\w+) \(i : In\) \(r : Regs\) : BitVec (\d+) := (.*)$", text, re.M):
    defs[m[1]] = m[3]; order.append(m[1])
nxt = dict(re.findall(r"^  (\w+) := (.*)$", text[text.index("def next"):text.index("def out_")], re.M))
cone_cache = {}
def refs(e): return [n for n in re.findall(r"\b(\w+) i r\b", e) if n in defs]
def cone(e):
    """The nets that an expression depends on, in the order of the file."""
    seen, st = set(), refs(e)
    while st:
        n = st.pop()
        if n in seen: continue
        seen.add(n); st += refs(defs[n])
    return [n for n in order if n in seen]
q = lambda e: re.sub(r"(?<![.\w])(n\d+_*|w_\w+) i r", lambda m: ns + "." + m[0], e)
HEAD = f"""
/-!
# State machine {sid}: the netlist does what the specification says

`{ns}` is the netlist of state machine {sid}, as Yosys makes it from the Verilog. `Rtl.Spec` says in
readable definitions what a state machine does in one clock. Each theorem here is about one register
or one output, and says that the two agree whatever the inputs and the registers hold. Its proof has
the nets on which the register or output depends as hypotheses. The rest is up to `bv_decide`, which
asks a SAT solver and checks the answer in Lean.

Written by `tools/rtl/mkeq.py`.
-/
"""
L = ["import Rtl.SpecSimp", f"import {ns}", "set_option linter.all false", "set_option maxHeartbeats 0",
     "set_option maxRecDepth 100000", *HEAD.split("\n"), f"namespace {ns}Eq", "open Rtl.Sm", ""]
OUT = dict(pins_out_o="outPinsOut", pins_dir_o="outPinsDir", irq_o="outIrq", u_tx_pop="outTxPop", u_rx_push="outRxPush",
           u_rx_wdata="outRxData", u_tx_push="outTxPush", u_rx_pop="outRxPop", rxf_rdata="outRxfData", instr_o="outInstr")
if want == ["regs"]: want = list(nxt)
if want == ["outs"]: want = list(OUT)
for f in want:
    if f in OUT:
        e = defs["out_" + f]; c = cone(e)
        L += [f"/-- The output `{f}`, which depends on {len(c)} nets. -/",
              f"theorem out_{f} (i : In) (r : Regs) : {ns}.out_{f} i r = Spec.{OUT[f]} {sid}#2 i r := by",
              f"  show {q(e)} = _", "  simp only [rtl_spec]"]
        L += [f"  have h{k} := {ns}.{n}.eq_1 i r" for k, n in enumerate(c)]
        L += ["  simp_all" if f == "rxf_rdata" else "  bv_decide (config := { timeout := 600 })", ""]
        continue
    c = cone(nxt[f])
    L += [f"/-- The register `{f}` after a clock, which depends on {len(c)} nets. -/",
          f"theorem {f} (i : In) (r : Regs) : ({ns}.next i r).{f} = (Spec.next {sid}#2 i r).{f} := by",
          f"  show {q(nxt[f])} = _",
          "  dsimp only [Spec.next]", "  simp only [rtl_spec]"]
    L += [f"  have h{k} := {ns}.{n}.eq_1 i r" for k, n in enumerate(c)]
    L += ["  bv_decide (config := { timeout := 600 })", ""]
L += [f"end {ns}Eq", ""]
open(out, "w").write("\n".join(L))
print(out, {f: len(cone(nxt.get(f) or defs["out_" + f])) for f in want})
