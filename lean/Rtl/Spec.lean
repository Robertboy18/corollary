import Std.Tactic.BVDecide
import Rtl.SmTypes
set_option linter.all false

/-!
# The state machine in bit vectors

The model in `Corollary.SM` counts with natural numbers and keeps a FIFO as a list. The Verilog has
counters of six bits and sees a FIFO through a few wires. This file sits in between. It says again
what `SM.tick` and one machine's part of `ChipState.step` do, with the counters as bit vectors, the
instruction as its sixteen bits, and each FIFO as what the machine sees of it. We wrote it from
`Corollary/SM.lean` and `Corollary/Chip.lean`, not from the Verilog.

The files `Rtl.BridgeA` to `Rtl.BridgeJ` prove that it does the same as the model, and the generated
files `Rtl.Sm0_a` and so on that the Verilog does the same as this.
-/

namespace Rtl.Spec
open Rtl.Sm

/-- A 32-bit word. -/
abbrev W := BitVec 32

/-- A threshold or a number of bits, as it stands in the register: 0 means 32. -/
def thr (t : BitVec 5) : BitVec 6 := if t = 0#5 then 32#6 else t.setWidth 6
/-- Add two counts, but stop at 32. -/
def sat32 (a b : BitVec 6) : BitVec 6 :=
  if 32#7 < a.setWidth 7 + b.setWidth 7 then 32#6 else a + b
/-- A word with the low `n` bits set. -/
def lowMask (n : BitVec 6) : W := 0xFFFFFFFF#32 >>> (32#6 - n)
/-- Rotate to the left. -/
def rotl (v : W) (b : BitVec 5) : W := (v <<< b) ||| (v >>> (32#6 - b.setWidth 6))
/-- Rotate to the right. -/
def rotr (v : W) (b : BitVec 5) : W := (v >>> b) ||| (v <<< (32#6 - b.setWidth 6))
/-- Write `count` pins from pin `base` on, and leave the others as they are. -/
def writePins (base : BitVec 5) (count : BitVec 6) (value pins : W) : W :=
  (pins &&& ~~~(rotl (lowMask count) base)) ||| (rotl value base &&& rotl (lowMask count) base)
/-- The level of pin `k`. -/
def readPin (pins : W) (k : BitVec 5) : Bool := (pins >>> k).extractLsb' 0 1 == 1#1
/-- Shift `n` bits of `v` into the input shift register. -/
def shiftIn (right : Bool) (isr : W) (n : BitVec 6) (v : W) : W :=
  if right then (isr >>> n) ||| (v <<< (32#6 - n)) else (isr <<< n) ||| (v &&& lowMask n)
/-- The `n` bits that leave the output shift register. -/
def outBits (right : Bool) (osr : W) (n : BitVec 6) : W :=
  if right then osr &&& lowMask n else osr >>> (32#6 - n)
/-- What is left in the output shift register after `n` bits have been shifted out. -/
def outRest (right : Bool) (osr : W) (n : BitVec 6) : W := if right then osr >>> n else osr <<< n
/-- One bit goes through the CRC. -/
def crcStep (right : Bool) (poly crc : W) (b : Bool) : W :=
  if right then (crc >>> 1#1) ^^^ (if (crc.extractLsb' 0 1 == 1#1) != b then poly else 0#32)
  else (crc <<< 1#1) ^^^ (if (crc.extractLsb' 31 1 == 1#1) != b then poly else 0#32)
/-- The CRC register after a shift. It only takes part in shifts of one bit. -/
def crcFeed (right : Bool) (poly : W) (enabled : Bool) (n : BitVec 6) (b : Bool) (crc : W) : W :=
  if enabled && n == 1#6 then crcStep right poly crc b else crc
/-- Which interrupt flag an index means. If bit 4 is set, the number of the machine is added to the
two low bits. -/
def irqIndex (smId : BitVec 2) (idx : BitVec 5) : BitVec 3 :=
  if idx.extractLsb' 4 1 = 1#1 then idx.extractLsb' 2 1 ++ (idx.extractLsb' 0 2 + smId)
  else idx.extractLsb' 0 3
/-- Whether interrupt flag `k` is up. -/
def flag (f : BitVec 8) (k : BitVec 3) : Bool := (f >>> k).extractLsb' 0 1 == 1#1
/-- Raise interrupt flag `k`. -/
def setFlag (f : BitVec 8) (k : BitVec 3) : BitVec 8 := f ||| (1#8 <<< k)
/-- Clear interrupt flag `k`. -/
def clearFlag (f : BitVec 8) (k : BitVec 3) : BitVec 8 := f &&& ~~~(1#8 <<< k)

/-- What a machine reads during one execution cycle. -/
structure Env where
  wrapBottom : BitVec 5
  wrapTop : BitVec 5
  jmpPin : BitVec 5
  sideEn : Bool
  sidePindir : Bool
  statusSel : Bool
  statusN : BitVec 3
  autopush : Bool
  autopull : Bool
  inRight : Bool
  outRight : Bool
  pushThresh : BitVec 5
  pullThresh : BitVec 5
  crcIn : Bool
  crcOut : Bool
  crcRight : Bool
  outBase : BitVec 5
  setBase : BitVec 5
  sidesetBase : BitVec 5
  inBase : BitVec 5
  outCount : BitVec 6
  setCount : BitVec 3
  sidesetCount : BitVec 3
  crcPoly : W
  pinsIn : W
  /-- the word at the program counter -/
  fetch : BitVec 16
  txEmpty : Bool
  txLevel : BitVec 3
  txHead : W
  rxFull : Bool
  rxLevel : BitVec 3

/-- The working registers, the shared pins and interrupt flags, and what the instruction asked for
(`ExecResult`). -/
structure R where
  x : W
  y : W
  isr : W
  osr : W
  crc : W
  isrCnt : BitVec 6
  osrCnt : BitVec 6
  irqSetDone : Bool
  txStall : Bool
  rxStall : Bool
  pinsOut : W
  pinsDir : W
  irq : BitVec 8
  txPop : Bool
  rxPush : Bool
  rxData : W
  stalled : Bool
  jump : Bool
  jumpTo : BitVec 5
  exec : Bool
  execNext : BitVec 16

/-- How many pins `out` and `mov` write, at most 32. -/
def outCount (e : Env) : BitVec 6 := if 32#6 < e.outCount then 32#6 else e.outCount
/-- How many pins `set` writes, at most 5. -/
def setCount (e : Env) : BitVec 6 := if 5#3 < e.setCount then 5#6 else e.setCount.setWidth 6
/-- How many pins side-set writes, at most 5. -/
def sideCount (e : Env) : BitVec 3 := if 5#3 < e.sidesetCount then 5#3 else e.sidesetCount

/-- `jmp`, with the condition and the address as they stand in the instruction. -/
def execJmp (e : Env) (s : R) (cond : BitVec 3) (addr : BitVec 5) : R :=
  { s with
    x := if cond = 2#3 then s.x - 1#32 else s.x
    y := if cond = 4#3 then s.y - 1#32 else s.y
    jump :=
      if cond = 0#3 then true
      else if cond = 1#3 then s.x == 0#32
      else if cond = 2#3 then s.x != 0#32
      else if cond = 3#3 then s.y == 0#32
      else if cond = 4#3 then s.y != 0#32
      else if cond = 5#3 then s.x != s.y
      else if cond = 6#3 then readPin e.pinsIn e.jmpPin
      else decide (s.osrCnt < thr e.pullThresh)
    jumpTo := addr }

/-- What `wait` does: the machine stands still until a pin or an interrupt flag has the level `pol`.
Waiting for a flag to be up also takes it down. -/
def execWait (e : Env) (smId : BitVec 2) (s : R) (pol : Bool) (src : BitVec 2)
    (idx : BitVec 5) : R :=
  if src = 0#2 then { s with stalled := readPin e.pinsIn idx != pol }
  else if src = 1#2 then { s with stalled := readPin e.pinsIn (e.inBase + idx) != pol }
  else if src = 2#2 then
    if flag s.irq (irqIndex smId idx) != pol then { s with stalled := true }
    else if pol then { s with irq := clearFlag s.irq (irqIndex smId idx) }
    else s
  else s

/-- What `in` does: bits from `src` are shifted into the input shift register. With autopush on, a
full register goes to the RX FIFO. -/
def execIn (e : Env) (s : R) (src : BitVec 3) (count : BitVec 5) : R :=
  let n := thr count
  let v :=
    if src = 0#3 then rotr e.pinsIn e.inBase
    else if src = 1#3 then s.x
    else if src = 2#3 then s.y
    else if src = 6#3 then s.isr
    else if src = 7#3 then s.osr
    else 0#32
  let isr := shiftIn e.inRight s.isr n v
  let cnt := sat32 s.isrCnt n
  let crc := crcFeed e.crcRight e.crcPoly e.crcIn n (v.extractLsb' 0 1 == 1#1) s.crc
  if e.autopush && decide (thr e.pushThresh ≤ cnt) then
    if e.rxFull then { s with rxStall := true, stalled := true }
    else { s with isr := 0#32, isrCnt := 0#6, rxPush := true, rxData := isr, crc := crc }
  else { s with isr := isr, isrCnt := cnt, crc := crc }

/-- What `out` does: bits leave the output shift register and go to `dst`. With autopull on it waits
if the register is used up. -/
def execOut (e : Env) (s : R) (dst : BitVec 3) (count : BitVec 5) : R :=
  let n := thr count
  if e.autopull && decide (thr e.pullThresh ≤ s.osrCnt) then
    { s with txStall := true, stalled := true }
  else
    let v := outBits e.outRight s.osr n
    let s := { s with
      osr := outRest e.outRight s.osr n
      osrCnt := sat32 s.osrCnt n
      crc := crcFeed e.crcRight e.crcPoly e.crcOut n (v.extractLsb' 0 1 == 1#1) s.crc }
    if dst = 0#3 then { s with pinsOut := writePins e.outBase (outCount e) v s.pinsOut }
    else if dst = 1#3 then { s with x := v }
    else if dst = 2#3 then { s with y := v }
    else if dst = 3#3 then s
    else if dst = 4#3 then { s with pinsDir := writePins e.outBase (outCount e) v s.pinsDir }
    else if dst = 5#3 then { s with jump := true, jumpTo := v.extractLsb' 0 5 }
    else if dst = 6#3 then { s with isr := v, isrCnt := n }
    else { s with exec := true, execNext := v.extractLsb' 0 16 }

/-- What `push` does: the input shift register goes to the RX FIFO and is cleared. With `ifFull`
that only happens if enough bits are in it. If the FIFO is full, the machine waits, or without
`block` it loses the word. -/
def execPush (e : Env) (s : R) (ifFull block : Bool) : R :=
  if ifFull && decide (s.isrCnt < thr e.pushThresh) then s
  else if e.rxFull then
    if block then { s with rxStall := true, stalled := true }
    else { s with isr := 0#32, isrCnt := 0#6, rxStall := true }
  else { s with isr := 0#32, isrCnt := 0#6, rxPush := true, rxData := s.isr }

/-- What `pull` does: the output shift register gets the next word of the TX FIFO. With `ifEmpty` or
with autopull on, that only happens if enough bits have left it. If the FIFO is empty, the machine
waits, or without `block` it takes X. -/
def execPull (e : Env) (s : R) (ifEmpty block : Bool) : R :=
  if (ifEmpty || e.autopull) && decide (s.osrCnt < thr e.pullThresh) then s
  else if e.txEmpty then
    if block then { s with txStall := true, stalled := true }
    else { s with osr := s.x, osrCnt := 0#6 }
  else { s with osr := e.txHead, osrCnt := 0#6, txPop := true }

/-- What a `mov` does on the way: nothing, invert, or reverse the bits. `rev` is the source with its
bits reversed. -/
def movApply (op : BitVec 2) (a rev : W) : W :=
  if op = 1#2 then ~~~a else if op = 2#2 then rev else a

/-- Where a `mov` takes its word from. -/
def movSource (e : Env) (s : R) (src : BitVec 3) (status : W) : W :=
  if src = 0#3 then rotr e.pinsIn e.inBase
  else if src = 1#3 then s.x
  else if src = 2#3 then s.y
  else if src = 3#3 then 0#32
  else if src = 4#3 then s.crc
  else if src = 5#3 then status
  else if src = 6#3 then s.isr
  else s.osr

/-- What `mov` does: a word goes from `src` to `dst`, as it is, inverted, or with its bits reversed. -/
def execMov (e : Env) (s : R) (dst : BitVec 3) (op : BitVec 2) (src : BitVec 3)
    (status : W) : R :=
  let a := movSource e s src status
  let v := movApply op a a.reverse
  if dst = 0#3 then { s with pinsOut := writePins e.outBase (outCount e) v s.pinsOut }
  else if dst = 1#3 then { s with x := v }
  else if dst = 2#3 then { s with y := v }
  else if dst = 3#3 then { s with crc := v }
  else if dst = 4#3 then { s with exec := true, execNext := v.extractLsb' 0 16 }
  else if dst = 5#3 then { s with jump := true, jumpTo := v.extractLsb' 0 5 }
  else if dst = 6#3 then { s with isr := v, isrCnt := 0#6 }
  else { s with osr := v, osrCnt := 0#6 }

/-- What `irq` does: it raises an interrupt flag, or takes it down (`clear`). With `wait` it raises
the flag and then waits for it to clear. -/
def execIrq (smId : BitVec 2) (s : R) (clear wait : Bool) (idx : BitVec 5) : R :=
  let k := irqIndex smId idx
  if clear then { s with irq := clearFlag s.irq k }
  else if wait then
    if s.irqSetDone then
      if flag s.irq k then { s with stalled := true } else s
    else { s with irqSetDone := true, irq := setFlag s.irq k, stalled := true }
  else { s with irq := setFlag s.irq k }

/-- What `set` does: the five bits `data` go to pins, to pin directions, to X or to Y. -/
def execSet (e : Env) (s : R) (dst : BitVec 3) (data : BitVec 5) : R :=
  if dst = 0#3 then
    { s with pinsOut := writePins e.setBase (setCount e) (data.setWidth 32) s.pinsOut }
  else if dst = 1#3 then { s with x := data.setWidth 32 }
  else if dst = 2#3 then { s with y := data.setWidth 32 }
  else if dst = 4#3 then
    { s with pinsDir := writePins e.setBase (setCount e) (data.setWidth 32) s.pinsDir }
  else s

/-- Execute the word `w` (`execOp` after `decode` in the model). -/
def execOp (e : Env) (smId : BitVec 2) (s : R) (status : W) (w : BitVec 16) : R :=
  let opc := w.extractLsb' 13 3
  let f75 := w.extractLsb' 5 3
  let f40 := w.extractLsb' 0 5
  let b7 := w.extractLsb' 7 1 == 1#1
  let b6 := w.extractLsb' 6 1 == 1#1
  let b5 := w.extractLsb' 5 1 == 1#1
  if opc = 0#3 then execJmp e s f75 f40
  else if opc = 1#3 then execWait e smId s b7 (w.extractLsb' 5 2) f40
  else if opc = 2#3 then execIn e s f75 f40
  else if opc = 3#3 then execOut e s f75 f40
  else if opc = 4#3 then (if b7 then execPull e s b6 b5 else execPush e s b6 b5)
  else if opc = 5#3 then execMov e s f75 (w.extractLsb' 3 2) (w.extractLsb' 0 3) status
  else if opc = 6#3 then execIrq smId s b6 b5 f40
  else execSet e s f75 f40

/-! ## Delay and side-set (`splitDs` and `applySideSet` in the model) -/

/-- How many of the five bits are left for the delay. -/
def delayBits (e : Env) : BitVec 3 :=
  if (if e.sideEn then 4#3 else 5#3) < sideCount e then 0#3
  else (if e.sideEn then 4#3 else 5#3) - sideCount e
/-- Whether this instruction has a side-set value. -/
def sideEnable (e : Env) (ds : BitVec 5) : Bool :=
  if e.sideEn then ds.extractLsb' 4 1 == 1#1 else sideCount e != 0#3
/-- The side-set value of an instruction, from `ds`, the five bits that delay and side-set share. -/
def sideData (e : Env) (ds : BitVec 5) : BitVec 5 :=
  (ds >>> delayBits e) &&& ((1#5 <<< sideCount e) - 1#5)
/-- The delay of an instruction, from `ds`, the five bits that delay and side-set share. -/
def delay (e : Env) (ds : BitVec 5) : BitVec 5 := ds &&& ((1#5 <<< delayBits e) - 1#5)

/-- `pins` with the side-set value written. -/
def sideSet (e : Env) (ds : BitVec 5) (pins : W) : W :=
  writePins e.sidesetBase ((sideCount e).setWidth 6) ((sideData e ds).setWidth 32) pins
/-- The side-set, which writes levels or directions as the settings say. -/
def applySideSet (e : Env) (ds : BitVec 5) (s : R) : R :=
  if sideEnable e ds && sideCount e != 0#3 then
    if e.sidePindir then { s with pinsDir := sideSet e ds s.pinsDir }
    else { s with pinsOut := sideSet e ds s.pinsOut }
  else s

/-! ## One execution cycle -/

/-- The registers that steer the machine, which `SM.tick` reads and writes besides those in `R`. -/
structure Ctl where
  pc : BitVec 5
  delay : BitVec 5
  execPending : BitVec 16
  execValid : Bool
  hostExec : Bool
  stalled : Bool

/-- The word to execute: one that is waiting, from `exec` or the host, or the one at the program
counter. -/
def word (e : Env) (c : Ctl) : BitVec 16 := if c.execValid then c.execPending else e.fetch

/-- Whether the word is a `pull`. -/
def isPull (w : BitVec 16) : Bool := w.extractLsb' 13 3 == 4#3 && w.extractLsb' 7 1 == 1#1

/-- Whether autopull takes a word before this instruction. -/
def refills (e : Env) (w : BitVec 16) (s : R) : Bool :=
  !isPull w && e.autopull && decide (thr e.pullThresh ≤ s.osrCnt) && !e.txEmpty

/-- The registers after autopull (`autopullRefill`). -/
def refill (e : Env) (w : BitVec 16) (s : R) : R :=
  if refills e w s then { s with osr := e.txHead, osrCnt := 0#6, txPop := true } else s

/-- What `mov` from `status` gives (`statusValue`), with the TX FIFO as it is after autopull. -/
def status (e : Env) (popped : Bool) : W :=
  if (if e.statusSel then e.rxLevel else if popped then e.txLevel - 1#3 else e.txLevel) < e.statusN
  then 0xFFFFFFFF#32 else 0#32

/-- One attempt at the instruction: autopull, execute, side-set. -/
def attempt (e : Env) (smId : BitVec 2) (c : Ctl) (s : R) : R :=
  let w := word e c
  applySideSet e (w.extractLsb' 8 5)
    (execOp e smId (refill e w s) (status e (refills e w s)) w)

/-- The end of `SM.tick`: where the program goes next, and the delay. If the instruction has to
wait, nothing moves on. -/
def commit (e : Env) (c : Ctl) (r : R) : Ctl :=
  if r.stalled then { c with stalled := true }
  else
    { pc := if r.jump then r.jumpTo else if c.execValid then c.pc
        else if c.pc = e.wrapTop then e.wrapBottom else c.pc + 1#5
      delay := if c.hostExec || r.exec then 0#5 else delay e ((word e c).extractLsb' 8 5)
      execPending := r.execNext
      execValid := r.exec
      hostExec := false
      stalled := false }

/-- `SM.tick`: the registers that steer the machine and the working registers after one execution
cycle. -/
def tick (e : Env) (smId : BitVec 2) (c : Ctl) (s : R) : Ctl × R :=
  if c.delay != 0#5 && !c.hostExec then ({ c with delay := c.delay - 1#5 }, s)
  else
    let r := attempt e smId c s
    (commit e c r, if r.stalled then r else { r with irqSetDone := false })

end Rtl.Spec
