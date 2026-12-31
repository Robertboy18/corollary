#!/usr/bin/env python3
"""Generate register-level proofs for the top module.

    mktop.py DIRECTORY        (lean/Rtl, with the netlist Top.lean in it)

The top module has the program memory, the settings and the pins, and it wires the SPI port and the
three state machines together. There is one theorem for each register, about what it holds after a
clock, and one for each output and each input of a state machine. Their right-hand sides are written
in this script by hand. Each proof has the nets on which the register or output depends, its cone, as
hypotheses. The theorems go into the files TopEq0.lean to TopEq3.lean, so that Lean can check them in
parallel.
"""
import re, sys
R=sys.argv[1]+"/"   # lean/Rtl
text=open(R+'Top.lean').read()
defs={}; order=[]
for m in re.finditer(r"^@\[rtl_net\] def (\w+) \(i : In\) \(r : Regs\) : BitVec (\d+) := (.*)$",text,re.M): defs[m[1]]=m[3]; order.append(m[1])
nxt=dict(re.findall(r"^  (\w+) := (.*)$",text[text.index("def next"):text.index("def out_")],re.M))
refs=lambda e:[n for n in re.findall(r"\b(\w+) i r\b",e) if n in defs]
def cone(e):
    """The nets that an expression depends on, in the order of the file."""
    seen,st=set(),refs(e)
    while st:
        n=st.pop()
        if n in seen: continue
        seen.add(n); st+=refs(defs[n])
    return [n for n in order if n in seen]
q=lambda e: re.sub(r"(?<![.\w])(n\d+_*|w_\w+) i r",lambda m:"Top."+m[0],e)
W,A,V="i.u_spi_wr_strobe = 1#1","i.u_spi_addr","i.u_spi_wdata"
items=[]   # name of the theorem, its left-hand side, what the netlist has there, and the right-hand side
def reg(n,rhs): items.append(("next_"+n,f"(Top.next i r).{n}",nxt[n],rhs))
def out(n,rhs): items.append(("o_"+n,f"Top.out_{n} i r",defs["out_"+n],rhs))
for c in range(4):
    for j,(n,w) in {0:("clkdiv",16),1:("execctrl",21),2:("shiftctrl",17),5:("pinctrl",32),6:("crcpoly",32)}.items():
        v=V if w==32 else f"{V}.extractLsb' 0 {w}"
        reg(f"cfg_{n}_{c}", f"r.cfg_{n}_{c}" if c==3 else f"if {W} ∧ {A} = {32+8*c+j}#7 then {v} else r.cfg_{n}_{c}")
for w in range(32): reg(f"imem_{w}",f"if {W} ∧ {A} = {64+w}#7 then {V}.extractLsb' 0 16 else r.imem_{w}")
reg("pins_out","i.sm_2_u_sm_pins_out_o.extractLsb' 0 20"); reg("pins_dir","i.sm_2_u_sm_pins_dir_o.extractLsb' 0 8")
reg("ch_irq_0",f"if {W} ∧ {A} = 4#7 then i.sm_2_u_sm_irq_o &&& ~~~({V}.extractLsb' 0 8) else if {W} ∧ {A} = 5#7 then i.sm_2_u_sm_irq_o ||| {V}.extractLsb' 0 8 else i.sm_2_u_sm_irq_o")
for n,a,w in (("sm_enable",0,4),("oe_inv",9,8),("out_inv",10,15),("in_inv",13,20)): reg(n,f"if {W} ∧ {A} = {a}#7 then {V}.extractLsb' 0 {w} else r.{n}")
reg("sync2","r.sync1"); reg("sync1","i.ui_in.extractLsb' 3 5 ++ (r.pins_out.extractLsb' 8 7 ^^^ r.out_inv.extractLsb' 8 7) ++ i.uio_in")
for k in range(3):
    p=f"sm_{k}_u_sm_"
    out(p+"restart",f"if {W} ∧ {A} = 0#7 then {V}.extractLsb' {4+k} 1 else 0#1")
    out(p+"clkdiv_restart",f"if {W} ∧ {A} = 0#7 then {V}.extractLsb' {8+k} 1 else 0#1")
    out(p+"fdebug_clr",f"if {W} ∧ {A} = 2#7 then {V}.extractLsb' {24+k} 1 ++ {V}.extractLsb' {16+k} 1 ++ {V}.extractLsb' {8+k} 1 ++ {V}.extractLsb' {k} 1 else 0#4")
    for n,a in (("host_pc_we",3),("host_exec_we",4),("host_crc_we",7)): out(p+n,f"if {W} ∧ {A} = {32+8*k+a}#7 then 1#1 else 0#1")
    out(p+"txf_we",f"if {W} ∧ {A} = {16+k}#7 then 1#1 else 0#1"); out(p+"rxf_re",f"if i.u_spi_rd_strobe = 1#1 ∧ {A} = {20+k}#7 then 1#1 else 0#1")
    sel="r.imem_31"
    for w in reversed(range(31)): sel=f"if i.{p}imem_addr = {w}#5 then r.imem_{w} else {sel}"
    out(p+"imem_data",sel)
    out(p+"pins_in","((0#12 ++ (r.sync2 ^^^ r.in_inv)) &&& 0x000F80FF#32) ||| ((0#12 ++ r.pins_out) &&& 0x00007F00#32)")
out("uio_out","r.pins_out.extractLsb' 0 8 ^^^ r.out_inv.extractLsb' 0 8"); out("uio_oe","r.pins_dir ^^^ r.oe_inv")
out("uo_out","(r.pins_out.extractLsb' 8 7 ^^^ r.out_inv.extractLsb' 8 7) ++ i.u_spi_miso")
def head(j): return f"""
/-!
# What the top module does, register by register ({j+1} of {N})

`Rtl.Top` is the netlist of the top module, which has the program memory, the settings and the pins,
and wires the SPI port and the three state machines together. A theorem `next_x` says in readable
words what the register `x` holds after a clock, and a theorem `o_x` what the output `x` is. The
inputs of the state machines are outputs here, too. The theorems are spread over {N} files, so that
Lean can check them in parallel. `Rtl/ChipC.lean` and the files after it put them together.

Written by `tools/rtl/mktop.py`.
-/
"""
def doc(name):
    """The docstring of a theorem, from its name."""
    m=re.fullmatch(r"o_sm_(\d)_u_sm_(\w+)",name)
    if m: return f"/-- The input `{m[2]}` of state machine {m[1]}. -/"
    return f"/-- The register `{name[5:]}` after a clock. -/" if name.startswith("next_") else f"/-- The output `{name[2:]}`. -/"
N=4; parts=[items[k::N] for k in range(N)]
for j,part in enumerate(parts):
    L=["import Std.Tactic.BVDecide","import Rtl.Top","set_option linter.all false","set_option maxHeartbeats 0","set_option maxRecDepth 100000",*head(j).split("\n"),"namespace Rtl.TopEq","open Rtl.Top (In Regs)",""]
    for name,lhs,body,rhs in part:
        c=cone(body)
        L+=[doc(name),f"theorem {name} (i : In) (r : Regs) : {lhs} = ({rhs}) := by",(f"  unfold Top.out_{name[2:]}" if name.startswith("o_") else f"  show {q(body)} = _")]
        L+=[f"  have h{k} := Top.{n}.eq_1 i r" for k,n in enumerate(c)]
        L+=["  first | rfl | bv_decide (config := { timeout := 300 })",""]
    L+=["end Rtl.TopEq",""]
    open(R+f"TopEq{j}.lean","w").write("\n".join(L))
print(len(items),"theorems")
