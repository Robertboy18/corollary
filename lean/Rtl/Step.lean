import Rtl.Spec
set_option linter.all false

/-!
# One clock in bit vectors

`Rtl.Spec` has the execution cycle. This file puts the rest of a clock around it, as
`ChipState.step` does for one machine: first the host's read, which may take a word out of the RX
FIFO, then the machine if its divider has come around, then the host's write. The inputs and the
registers have the names that they have in the Verilog, and `next` gives the registers after the
clock. Like `Rtl.Spec` it's written from the model, from `Corollary/Chip.lean` and
`Corollary/Config.lean`.
-/

namespace Rtl.Spec
open Rtl.Sm

/-- A wire as a truth value. -/
def b (v : BitVec 1) : Bool := v == 1#1
/-- Bit `k` as a truth value. -/
def bit {n : Nat} (v : BitVec n) (k : Nat) : Bool := v.extractLsb' k 1 == 1#1

/-- The host reads the RX FIFO and there's a word in it. -/
def hostPop (i : In) : Bool := b i.rxf_re && !b i.u_rx_empty

/-- The settings, taken out of the configuration registers as `ExecCtrl.ofWord`, `ShiftCtrl.ofWord`
and `PinCtrl.ofWord` do, and the FIFOs as `SM.tick` sees them. -/
def envOf (i : In) : Env where
  wrapBottom := i.cfg_execctrl.extractLsb' 0 5
  wrapTop := i.cfg_execctrl.extractLsb' 5 5
  jmpPin := i.cfg_execctrl.extractLsb' 10 5
  sideEn := bit i.cfg_execctrl 15
  sidePindir := bit i.cfg_execctrl 16
  statusSel := bit i.cfg_execctrl 17
  statusN := i.cfg_execctrl.extractLsb' 18 3
  autopush := bit i.cfg_shiftctrl 0
  autopull := bit i.cfg_shiftctrl 1
  inRight := bit i.cfg_shiftctrl 2
  outRight := bit i.cfg_shiftctrl 3
  pushThresh := i.cfg_shiftctrl.extractLsb' 4 5
  pullThresh := i.cfg_shiftctrl.extractLsb' 9 5
  crcIn := bit i.cfg_shiftctrl 14
  crcOut := bit i.cfg_shiftctrl 15
  crcRight := bit i.cfg_shiftctrl 16
  outBase := i.cfg_pinctrl.extractLsb' 0 5
  setBase := i.cfg_pinctrl.extractLsb' 5 5
  sidesetBase := i.cfg_pinctrl.extractLsb' 10 5
  inBase := i.cfg_pinctrl.extractLsb' 15 5
  outCount := i.cfg_pinctrl.extractLsb' 20 6
  setCount := i.cfg_pinctrl.extractLsb' 26 3
  sidesetCount := i.cfg_pinctrl.extractLsb' 29 3
  crcPoly := i.cfg_crcpoly
  pinsIn := i.pins_in
  fetch := i.imem_data
  txEmpty := b i.u_tx_empty
  txLevel := i.u_tx_level
  txHead := i.u_tx_rdata
  rxFull := b i.u_rx_full && !hostPop i
  rxLevel := if hostPop i then i.u_rx_level - 1#3 else i.u_rx_level

/-- The registers that steer the machine. -/
def ctlOf (r : Regs) : Ctl where
  pc := r.pc
  delay := r.delay
  execPending := r.exec_pending
  execValid := b r.exec_valid
  hostExec := b r.host_exec
  stalled := b r.stalled

/-- The registers that an instruction works on, before anything has happened in this clock. -/
def workOf (i : In) (r : Regs) : R where
  x := r.x
  y := r.y
  isr := r.isr
  osr := r.osr
  crc := r.crc
  isrCnt := r.isr_cnt
  osrCnt := r.osr_cnt
  irqSetDone := b r.irq_set_done
  txStall := b r.f_txstall
  rxStall := b r.f_rxstall
  pinsOut := i.pins_out_i
  pinsDir := i.pins_dir_i
  irq := i.irq_i
  txPop := false
  rxPush := false
  rxData := 0#32
  stalled := false
  jump := false
  jumpTo := 0#5
  exec := false
  execNext := 0#16

/-- The machine executes in this clock: the host asked for it, or the machine is on and its divider
has come around. -/
def due (i : In) (r : Regs) : Bool := b r.host_exec || (b i.en && r.div_count == 0#16)

/-- The machine's part of the clock, before the host's write. -/
def core (smId : BitVec 2) (i : In) (r : Regs) : Ctl × R :=
  if due i r then tick (envOf i) smId (ctlOf r) (workOf i r) else (ctlOf r, workOf i r)

/-- A truth value as a wire. -/
def ofBool (v : Bool) : BitVec 1 := if v then 1#1 else 0#1

/-- The divider's counter after the clock. -/
def divNext (i : In) (r : Regs) : BitVec 16 :=
  if b i.en then
    if r.div_count = 0#16 then (if i.cfg_clkdiv = 0#16 then 0#16 else i.cfg_clkdiv - 1#16)
    else r.div_count - 1#16
  else r.div_count

/-- The registers after the clock: the machine's part and then the host's write. -/
def next (smId : BitVec 2) (i : In) (r : Regs) : Regs where
  pc := if b i.host_pc_we then i.host_pc_data else (core smId i r).1.pc
  x := if b i.restart then 0#32 else (core smId i r).2.x
  y := if b i.restart then 0#32 else (core smId i r).2.y
  isr := if b i.restart then 0#32 else (core smId i r).2.isr
  osr := if b i.restart then 0#32 else (core smId i r).2.osr
  crc := if b i.host_crc_we then i.host_crc_data else if b i.restart then 0#32 else (core smId i r).2.crc
  isr_cnt := if b i.restart then 0#6 else (core smId i r).2.isrCnt
  osr_cnt := if b i.restart then 32#6 else (core smId i r).2.osrCnt
  delay := if b i.restart then 0#5 else (core smId i r).1.delay
  exec_pending := if b i.host_exec_we then i.host_exec_data else (core smId i r).1.execPending
  exec_valid := ofBool (b i.host_exec_we || (!b i.restart && (core smId i r).1.execValid))
  host_exec := ofBool (b i.host_exec_we || (!b i.restart && (core smId i r).1.hostExec))
  irq_set_done := ofBool (!b i.restart && (core smId i r).2.irqSetDone)
  stalled := ofBool (!b i.restart && (core smId i r).1.stalled)
  div_count := if b i.clkdiv_restart then 0#16 else divNext i r
  f_txstall := ofBool ((core smId i r).2.txStall && !bit i.fdebug_clr 3)
  f_txover := ofBool ((b r.f_txover || (b i.txf_we && b i.u_tx_full && !(core smId i r).2.txPop))
    && !bit i.fdebug_clr 2)
  f_rxunder := ofBool ((b r.f_rxunder || (b i.rxf_re && b i.u_rx_empty)) && !bit i.fdebug_clr 1)
  f_rxstall := ofBool ((core smId i r).2.rxStall && !bit i.fdebug_clr 0)

/-- The pin levels that the machine hands on in this clock. -/
def outPinsOut (k : BitVec 2) (i : In) (r : Regs) : W := (core k i r).2.pinsOut
/-- The pin directions that the machine hands on. -/
def outPinsDir (k : BitVec 2) (i : In) (r : Regs) : W := (core k i r).2.pinsDir
/-- The interrupt flags that the machine hands on. -/
def outIrq (k : BitVec 2) (i : In) (r : Regs) : BitVec 8 := (core k i r).2.irq
/-- The machine takes a word out of the TX FIFO. -/
def outTxPop (k : BitVec 2) (i : In) (r : Regs) : BitVec 1 := ofBool (core k i r).2.txPop
/-- The machine puts a word into the RX FIFO. -/
def outRxPush (k : BitVec 2) (i : In) (r : Regs) : BitVec 1 := ofBool (core k i r).2.rxPush
/-- The word that it puts there. -/
def outRxData (k : BitVec 2) (i : In) (r : Regs) : W := (core k i r).2.rxData
/-- A word from the host goes into the TX FIFO, unless the FIFO is still full after the machine has
taken one out. -/
def outTxPush (k : BitVec 2) (i : In) (r : Regs) : BitVec 1 :=
  ofBool (b i.txf_we && (!b i.u_tx_full || (core k i r).2.txPop))
/-- A host read takes a word out of the RX FIFO. -/
def outRxPop (k : BitVec 2) (i : In) (r : Regs) : BitVec 1 := ofBool (hostPop i)
/-- What the host reads from the RX FIFO, which is 0 when it's empty. -/
def outRxfData (k : BitVec 2) (i : In) (r : Regs) : W := if b i.u_rx_empty then 0#32 else i.u_rx_rdata
/-- The instruction that is executed or waits to be, which the host can read. -/
def outInstr (k : BitVec 2) (i : In) (r : Regs) : BitVec 16 := word (envOf i) (ctlOf r)

end Rtl.Spec
