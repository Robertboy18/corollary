/-!
# Modeling PIO from the RP2040 datasheet

This file says what a PIO block of the RP2040 does on every clock, as an executable definition. It's
written from the text of the RP2040 datasheet (Raspberry Pi Ltd, chapter 3, with the section named
at every rule) and uses nothing of the model of Corollary. The state, the decoder and the way in
which machines share their pins are the datasheet's. `Pio.Every` proves that Corollary does the
same, for every program, and says where it doesn't.

`cycle` is one execution cycle of one state machine and `Block.clock` one system clock of a block.
Both have the value `none` where the datasheet doesn't say what happens: a reserved encoding (3.4),
or an instruction forced through `SMx_INSTR` into a machine that is in the middle of another one
(3.5.7 describes the forced instruction, not what becomes of the interrupted one).

Where the text can be read in more than one way, this file takes the following reading.

* Side-set takes place in every cycle in which its instruction is attempted, stalled or not (3.5.4:
  it "still takes place on cycles where the instruction stalls"). 3.2.4 says that it "always takes
  place on the first cycle", which leaves open whether it does so again.
* With autopull on, `PULL` "is a no-op when the OSR is full" (3.4.7.2, 3.5.4.2). Full is taken as
  "not yet shifted out to the threshold", the same condition as for `PULL IFEMPTY` and for the
  refill.
* The pseudo-code of 3.5.4.2 resets the output shift counter "if MOV or PULL". As in 3.2.3.3, that
  is a `MOV` whose destination is the OSR.
* `PUSH NOBLOCK` on a full FIFO clears the ISR (3.4.6.2), and with it the input shift counter.
* A stalled `IN` with autopush has done its shift (the first two lines of the pseudo-code of
  3.5.4.1) and retries only the push.
* A forced instruction that stalls is retried in every system clock, since forced instructions
  ignore the clock divider (3.5.7).

Three things aren't in the datasheet, and are choices of this file: the order of an access of the
system and the machines inside one clock (`Block.clock`), what a block does before its machines are
switched on, and the place at which the clock dividers start.

`OUT_STICKY`, `INLINE_OUT_EN` and `OUT_EN_SEL` are left out. They are off after reset, and no
directive of the assembler sets them.
-/

namespace Pio

/-! ## Configuration -/

/-- The fields of SMx_CLKDIV, SMx_EXECCTRL, SMx_SHIFTCTRL and SMx_PINCTRL, with their names and
reset values (3.7, tables 390 to 395). -/
structure Config where
  clkdivInt : BitVec 16 := 1
  clkdivFrac : BitVec 8 := 0
  sideEn : Bool := false
  sidePindir : Bool := false
  jmpPin : BitVec 5 := 0
  wrapTop : BitVec 5 := 31
  wrapBottom : BitVec 5 := 0
  statusSel : Bool := false
  statusN : BitVec 4 := 0
  fjoinRx : Bool := false
  fjoinTx : Bool := false
  pullThresh : BitVec 5 := 0
  pushThresh : BitVec 5 := 0
  outShiftdir : Bool := true
  inShiftdir : Bool := true
  autopull : Bool := false
  autopush : Bool := false
  /-- Bits of the delay/side-set field used for side-set, the enable bit included. -/
  sidesetCount : BitVec 3 := 0
  setCount : BitVec 3 := 5
  outCount : BitVec 6 := 0
  inBase : BitVec 5 := 0
  sidesetBase : BitVec 5 := 0
  setBase : BitVec 5 := 0
  outBase : BitVec 5 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Bit counts of `IN` and `OUT` (3.4.4.2, 3.4.5.2) and the two thresholds (table 392) run from 1 to
32, and 32 is written as 0. -/
def bits (n : BitVec 5) : Nat := if n = 0 then 32 else n.toNat

/-- Entries of the TX FIFO: four, eight when it is joined with the RX FIFO, none when the RX FIFO
has taken them (3.5.3). -/
def Config.txDepth (c : Config) : Nat := if c.fjoinRx then 0 else if c.fjoinTx then 8 else 4

/-- Entries of the RX FIFO (3.5.3). -/
def Config.rxDepth (c : Config) : Nat := if c.fjoinTx then 0 else if c.fjoinRx then 8 else 4

/-! ## State -/

/-- The registers of a state machine (3.2.3) and what it has to remember between cycles. -/
structure State where
  pc : BitVec 5 := 0
  x : BitVec 32 := 0
  y : BitVec 32 := 0
  isr : BitVec 32 := 0
  /-- Input shift counter: bits shifted in, up to 32. -/
  isrCount : Nat := 0
  osr : BitVec 32 := 0
  /-- Output shift counter: bits shifted out, up to 32. It's 32 after reset, which means that
  nothing is left (3.2.3.3). -/
  osrCount : Nat := 32
  tx : List (BitVec 32) := []
  rx : List (BitVec 32) := []
  /-- Delay cycles still to come. -/
  delay : Nat := 0
  /-- The instruction latch of `OUT EXEC`, `MOV EXEC` and SMx_INSTR (3.5.7). -/
  latch : Option (BitVec 16) := none
  /-- The latch was written through SMx_INSTR. -/
  forced : Bool := false
  /-- An `IRQ WAIT` has raised its flag and waits until it is lowered. -/
  irqWaiting : Bool := false
  /-- An `IN` has shifted and waits for room in the RX FIFO. -/
  pushWaiting : Bool := false
  /-- FDEBUG_TXSTALL and FDEBUG_RXSTALL (table 379). -/
  txStall : Bool := false
  rxStall : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What a machine sees of its surroundings: the levels of the GPIOs at the end of their way in
(`Inlet.seen`) and the IRQ flags. -/
structure Inputs where
  gpio : BitVec 32
  irq : BitVec 8

/-- What a machine asks for in one clock (3.5.6, 3.2.6): new levels and new directions for the GPIOs
in a mask, flags to set and to clear. -/
structure Effect where
  outMask : BitVec 32 := 0
  outData : BitVec 32 := 0
  dirMask : BitVec 32 := 0
  dirData : BitVec 32 := 0
  irqSet : BitVec 8 := 0
  irqClear : BitVec 8 := 0
  deriving DecidableEq, Repr, Inhabited

/-- `reg` with the bits of `mask` taken from `data`. -/
def put (mask data reg : BitVec 32) : BitVec 32 := (reg &&& ~~~mask) ||| (data &&& mask)

/-- The `count` GPIOs from `base` on, wrapping after GPIO 31 (3.5.6). -/
def pins (base : BitVec 5) (count : Nat) : BitVec 32 := (BitVec.ofNat 32 (2 ^ count - 1)).rotateLeft base.toNat

/-- `data` moved so that its lowest bit is at GPIO `base` (3.5.6). -/
def onPins (base : BitVec 5) (data : BitVec 32) : BitVec 32 := data.rotateLeft base.toNat

/-- Write `data` to the levels of the `count` GPIOs from `base` on. -/
def levels (base : BitVec 5) (count : Nat) (data : BitVec 32) : Effect := { outMask := pins base count, outData := onPins base data }

/-- Write `data` to the directions of the `count` GPIOs from `base` on. -/
def directions (base : BitVec 5) (count : Nat) (data : BitVec 32) : Effect := { dirMask := pins base count, dirData := onPins base data }

/-- What an attempt at an instruction comes to. -/
inductive Outcome where
  /-- Done. -/
  | next (s : State) (e : Effect)
  /-- Done, and the program goes on at `target`. -/
  | jump (target : BitVec 5) (s : State) (e : Effect)
  /-- Done, and the next instruction is `w` (`OUT EXEC`, `MOV EXEC`). -/
  | exec (w : BitVec 16) (s : State) (e : Effect)
  /-- Not done. The machine tries again in its next cycle (3.2.4). -/
  | stall (s : State) (e : Effect)

/-! ## Instructions (3.4) -/

/-- `JMP` (3.4.2.2). `X--` and `Y--` always decrement, and test the value from before. -/
def jmp (c : Config) (i : Inputs) (s : State) (cond : Nat) (target : BitVec 5) : Outcome :=
  let go (taken : Bool) (s : State) : Outcome := if taken then .jump target s {} else .next s {}
  match cond with
  | 0 => go true s
  | 1 => go (s.x == 0) s
  | 2 => go (s.x != 0) { s with x := s.x - 1 }
  | 3 => go (s.y == 0) s
  | 4 => go (s.y != 0) { s with y := s.y - 1 }
  | 5 => go (s.x != s.y) s
  | 6 => go (i.gpio.getLsbD c.jmpPin.toNat) s
  | _ => go (decide (s.osrCount < bits c.pullThresh)) s

/-- The IRQ flag of an index field (3.4.3.2, 3.4.9.2), which is its three low bits. With bit 4 set,
the number of the machine is added to the two lowest of them, modulo 4. -/
def flagOf (id : Nat) (index : BitVec 5) : Nat :=
  if index.getLsbD 4 then (index.getLsbD 2).toNat * 4 + (index.toNat % 4 + id) % 4 else index.toNat % 8

/-- The mask of IRQ flag `k`. -/
def flag (k : Nat) : BitVec 8 := 1#8 <<< k

/-- `WAIT` (3.4.3.2). `WAIT 1 IRQ` clears the flag that it has waited for. -/
def wait (c : Config) (id : Nat) (i : Inputs) (s : State) (polarity : Bool) (source : Nat) (index : BitVec 5) : Option Outcome :=
  match source with
  | 0 => some (if i.gpio.getLsbD index.toNat = polarity then .next s {} else .stall s {})
  | 1 => some (if i.gpio.getLsbD ((c.inBase.toNat + index.toNat) % 32) = polarity then .next s {} else .stall s {})
  | 2 => some (if i.irq.getLsbD (flagOf id index) = polarity then
        .next s (if polarity then { irqClear := flag (flagOf id index) } else {}) else .stall s {})
  | _ => none

/-- The `n` lowest bits of `v`. -/
def low (n : Nat) (v : BitVec 32) : BitVec 32 := (v.setWidth n).setWidth 32

/-- The source of an `IN` (3.4.4.2). -/
def inSource (c : Config) (i : Inputs) (s : State) : Nat → Option (BitVec 32)
  | 0 => some (i.gpio.rotateRight c.inBase.toNat)
  | 1 => some s.x
  | 2 => some s.y
  | 3 => some 0
  | 6 => some s.isr
  | 7 => some s.osr
  | _ => none

/-- An `IN` of the `n` lowest bits of `v` (3.4.4.2), with the pseudo-code of autopush (3.5.4.1). The
register is shifted to make room and the bits are copied into the gap. -/
def shiftIn (c : Config) (s : State) (n : Nat) (v : BitVec 32) : Outcome :=
  let isr := if s.pushWaiting then s.isr
    else if c.inShiftdir then s.isr >>> n ||| low n v <<< (32 - n) else s.isr <<< n ||| low n v
  let isrCount := if s.pushWaiting then s.isrCount else min 32 (s.isrCount + n)
  if c.autopush ∧ bits c.pushThresh ≤ isrCount then
    if s.rx.length < c.rxDepth then .next { s with rx := s.rx ++ [isr], isr := 0, isrCount := 0, pushWaiting := false } {}
    else .stall { s with isr, isrCount, pushWaiting := true, rxStall := true } {}
  else .next { s with isr, isrCount } {}

/-- `OUT` (3.4.5.2). With autopull on, an `OUT` that finds the OSR shifted out to the threshold
stalls (3.5.4.2, see `refill`). -/
def out (c : Config) (s : State) (destination : Nat) (count : BitVec 5) : Outcome :=
  let n := bits count
  if c.autopull ∧ bits c.pullThresh ≤ s.osrCount then .stall { s with txStall := s.txStall || s.tx.isEmpty } {}
  else
    let v := if c.outShiftdir then low n s.osr else s.osr >>> (32 - n)
    let s := { s with osr := if c.outShiftdir then s.osr >>> n else s.osr <<< n, osrCount := min 32 (s.osrCount + n) }
    match destination with
    | 0 => .next s (levels c.outBase c.outCount.toNat v)
    | 1 => .next { s with x := v } {}
    | 2 => .next { s with y := v } {}
    | 3 => .next s {}
    | 4 => .next s (directions c.outBase c.outCount.toNat v)
    | 5 => .jump (v.setWidth 5) s {}
    | 6 => .next { s with isr := v, isrCount := n } {}
    | _ => .exec (v.setWidth 16) s {}

/-- `PUSH` (3.4.6.2). -/
def push (c : Config) (s : State) (ifFull block : Bool) : Outcome :=
  if ifFull ∧ s.isrCount < bits c.pushThresh then .next s {}
  else if s.rx.length < c.rxDepth then .next { s with rx := s.rx ++ [s.isr], isr := 0, isrCount := 0 } {}
  else if block then .stall { s with rxStall := true } {}
  else .next { s with isr := 0, isrCount := 0, rxStall := true } {}

/-- `PULL` (3.4.7.2, and for autopull 3.5.4.2). -/
def pull (c : Config) (s : State) (ifEmpty block : Bool) : Outcome :=
  if (ifEmpty ∨ c.autopull) ∧ s.osrCount < bits c.pullThresh then .next s {}
  else match s.tx with
    | w :: tx => .next { s with osr := w, osrCount := 0, tx } {}
    | [] => if block then .stall { s with txStall := true } {} else .next { s with osr := s.x, osrCount := 0 } {}

/-- The source of a `MOV` (3.4.8.2). STATUS is all ones when the level of the FIFO that STATUS_SEL
selects is below STATUS_N (table 391). -/
def movSource (c : Config) (i : Inputs) (s : State) : Nat → Option (BitVec 32)
  | 0 => some (i.gpio.rotateRight c.inBase.toNat)
  | 1 => some s.x
  | 2 => some s.y
  | 3 => some 0
  | 5 => some (if (if c.statusSel then s.rx.length else s.tx.length) < c.statusN.toNat then BitVec.allOnes 32 else 0)
  | 6 => some s.isr
  | 7 => some s.osr
  | _ => none

/-- The operation of a `MOV` (3.4.8.2). -/
def movOperation (v : BitVec 32) : Nat → Option (BitVec 32)
  | 0 => some v
  | 1 => some (~~~v)
  | 2 => some v.reverse
  | _ => none

/-- The destination of a `MOV` (3.4.8.2). -/
def movTo (c : Config) (s : State) (v : BitVec 32) : Nat → Option Outcome
  | 0 => some (.next s (levels c.outBase c.outCount.toNat v))
  | 1 => some (.next { s with x := v } {})
  | 2 => some (.next { s with y := v } {})
  | 4 => some (.exec (v.setWidth 16) s {})
  | 5 => some (.jump (v.setWidth 5) s {})
  | 6 => some (.next { s with isr := v, isrCount := 0 } {})
  | 7 => some (.next { s with osr := v, osrCount := 0 } {})
  | _ => none

/-- `MOV` (3.4.8.2). -/
def mov (c : Config) (i : Inputs) (s : State) (destination operation source : Nat) : Option Outcome :=
  (movSource c i s source).bind fun v => (movOperation v operation).bind fun v => movTo c s v destination

/-- `IRQ` (3.4.9.2). `IRQ WAIT` raises its flag once and is done when it finds the flag lowered. -/
def irq (id : Nat) (i : Inputs) (s : State) (clear wait : Bool) (index : BitVec 5) : Outcome :=
  if clear then .next s { irqClear := flag (flagOf id index) }
  else if !wait then .next s { irqSet := flag (flagOf id index) }
  else if !s.irqWaiting then .stall { s with irqWaiting := true } { irqSet := flag (flagOf id index) }
  else if i.irq.getLsbD (flagOf id index) then .stall s {}
  else .next s {}

/-- `SET` (3.4.10.2). -/
def set (c : Config) (s : State) (destination : Nat) (data : BitVec 5) : Option Outcome :=
  match destination with
  | 0 => some (.next s (levels c.setBase c.setCount.toNat (data.setWidth 32)))
  | 1 => some (.next { s with x := data.setWidth 32 } {})
  | 2 => some (.next { s with y := data.setWidth 32 } {})
  | 4 => some (.next s (directions c.setBase c.setCount.toNat (data.setWidth 32)))
  | _ => none

/-- One attempt at the instruction `w`, by table 373 (3.4.1). It's `none` for the encodings that the
tables of 3.4 call reserved, and for bits that they show as 0 when they aren't. -/
def execute (c : Config) (id : Nat) (i : Inputs) (s : State) (w : BitVec 16) : Option Outcome :=
  let f := (w.extractLsb' 5 3).toNat
  let g := w.extractLsb' 0 5
  match (w.extractLsb' 13 3).toNat with
  | 0 => some (jmp c i s f g)
  | 1 => wait c id i s (w.getLsbD 7) (w.extractLsb' 5 2).toNat g
  | 2 => (inSource c i s f).map (shiftIn c s (bits g))
  | 3 => some (out c s f g)
  | 4 => if g ≠ 0 then none
      else if w.getLsbD 7 then some (pull c s (w.getLsbD 6) (w.getLsbD 5)) else some (push c s (w.getLsbD 6) (w.getLsbD 5))
  | 5 => mov c i s f (w.extractLsb' 3 2).toNat (w.extractLsb' 0 3).toNat
  | 6 => if w.getLsbD 7 then none else some (irq id i s (w.getLsbD 6) (w.getLsbD 5) g)
  | _ => set c s f g

/-! ## Delay and side-set (3.4.1, 3.5.1) -/

/-- The delay of an instruction: the bits of its delay/side-set field that side-set leaves. -/
def delayOf (c : Config) (w : BitVec 16) : Nat := (w.extractLsb' 8 5).toNat % 2 ^ (5 - c.sidesetCount.toNat)

/-- The side-set of an instruction: its data and the number of pins, or `none` if it has none. With
SIDE_EN, the top bit of the field says whether this instruction has one. -/
def sideOf (c : Config) (w : BitVec 16) : Option (Nat × Nat) :=
  let field := (w.extractLsb' 8 5).toNat / 2 ^ (5 - c.sidesetCount.toNat)
  if c.sidesetCount = 0 then none
  else if c.sideEn then
    if w.getLsbD 12 then some (field % 2 ^ (c.sidesetCount.toNat - 1), c.sidesetCount.toNat - 1) else none
  else some (field, c.sidesetCount.toNat)

/-- The effect of an instruction together with its side-set. Where both write a GPIO, the side-set
wins (3.5.1). -/
def withSide (c : Config) (w : BitVec 16) (e : Effect) : Effect :=
  match sideOf c w with
  | none => e
  | some (data, count) =>
      let mask := pins c.sidesetBase count
      let data := onPins c.sidesetBase (BitVec.ofNat 32 data)
      if c.sidePindir then { e with dirMask := e.dirMask ||| mask, dirData := put mask data e.dirData }
      else { e with outMask := e.outMask ||| mask, outData := put mask data e.outData }

/-! ## One execution cycle -/

/-- The end of every cycle under autopull (3.5.4.2): an OSR shifted out to the threshold is filled
from the TX FIFO. The datasheet has one pseudo-code for cycles with an `OUT` and one for the others.
Both end with this step. The one for `OUT` begins with a test that is in `out`, and when that test
makes the `OUT` stall, this step is what is left of it. -/
def refill (c : Config) (s : State) : State :=
  if c.autopull ∧ bits c.pullThresh ≤ s.osrCount then
    match s.tx with
    | w :: tx => { s with osr := w, osrCount := 0, tx }
    | [] => s
  else s

/-- Where the program goes on after the instruction at `pc` (3.5.2). -/
def after (c : Config) (pc : BitVec 5) : BitVec 5 := if pc = c.wrapTop then c.wrapBottom else pc + 1

/-- The end of a cycle in which the machine attempted the instruction `w` in the state `s`. When the
instruction is done, the program goes on (3.5.2) and its delay begins. An instruction from the latch
does not advance the program counter, a forced one has no delay, and `OUT EXEC` and `MOV EXEC` have
none either (3.4.5.2, 3.4.8.2, 3.5.7). -/
def finish (c : Config) (s : State) (w : BitVec 16) : Outcome → State × Effect
  | .stall t e => (refill c t, withSide c w e)
  | .next t e => (refill c { t with
      pc := if s.latch.isSome then s.pc else after c s.pc
      delay := if s.forced then 0 else delayOf c w
      latch := none, forced := false, irqWaiting := false }, withSide c w e)
  | .jump target t e => (refill c { t with
      pc := target
      delay := if s.forced then 0 else delayOf c w
      latch := none, forced := false, irqWaiting := false }, withSide c w e)
  | .exec next t e => (refill c { t with
      pc := if s.latch.isSome then s.pc else after c s.pc
      delay := 0
      latch := some next, forced := false, irqWaiting := false }, withSide c w e)

/-- The instruction that the machine attempts next: the one in the latch, or the one at the program
counter. -/
def State.word (s : State) (mem : BitVec 5 → BitVec 16) : BitVec 16 := s.latch.getD (mem s.pc)

/-- The machine is in a delay cycle. A forced instruction does not wait for the end of a delay
(3.5.7). -/
def State.Idle (s : State) : Prop := s.delay ≠ 0 ∧ s.forced = false

/-- Whether a machine is in a delay cycle (`State.Idle`) can be decided. -/
instance (s : State) : Decidable s.Idle := by unfold State.Idle; infer_instance

/-- One execution cycle of machine `id`: a delay cycle, or an attempt at an instruction. -/
def cycle (c : Config) (id : Nat) (mem : BitVec 5 → BitVec 16) (i : Inputs) (s : State) : Option (State × Effect) :=
  if s.Idle then some (refill c { s with delay := s.delay - 1 }, {})
  else (execute c id i s (s.word mem)).map (finish c s (s.word mem))

/-! ## A block -/

/-- A state machine with its clock divider (3.5.5). -/
structure Machine where
  s : State := {}
  /-- "The clock divider repeatedly counts down from n, and emits an enable pulse when it reaches
  1." -/
  count : Nat := 1
  /-- Running total of the fractional part of the divisor, in units of 1/256. -/
  frac : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The divider in one clock. Each time the running total passes 1, the next period is one clock
longer. An integer part of 0 means 65536 (table 390). -/
def Machine.divide (c : Config) (m : Machine) : Machine :=
  if 1 < m.count then { m with count := m.count - 1 }
  else { m with
    count := (if c.clkdivInt = 0 then 65536 else c.clkdivInt.toNat) + (m.frac + c.clkdivFrac.toNat) / 256
    frac := (m.frac + c.clkdivFrac.toNat) % 256 }

/-- One system clock of machine `id`. It executes when it is on and its divider gives a pulse, and
at once when an instruction was forced (3.5.7). Dividers run whether the machine is on or not (table
377). -/
def Machine.clock (c : Config) (id : Nat) (mem : BitVec 5 → BitVec 16) (on : Bool) (i : Inputs) (m : Machine) :
    Option (Machine × Effect) :=
  if m.s.forced ∨ on ∧ m.count ≤ 1 then (cycle c id mem i m.s).map fun r => ({ m.divide c with s := r.1 }, r.2)
  else some (m.divide c, {})

/-- What the system does to a block in one clock, by a write or a read of one of its registers
(3.7). -/
inductive Bus where
  /-- Write TXFm. -/
  | push (m : Fin 3) (w : BitVec 32)
  /-- Read RXFm. -/
  | pop (m : Fin 3)
  /-- Write SMm_INSTR. -/
  | force (m : Fin 3) (w : BitVec 16)
  /-- Write IRQ: clear the flags of the mask. -/
  | clearIrq (mask : BitVec 8)
  /-- Write IRQ_FORCE: set the flags of the mask. -/
  | forceIrq (mask : BitVec 8)
  deriving DecidableEq, Repr

/-- A PIO block: state machines 0, 1 and 2, the output registers for levels and directions (3.5.6)
and the IRQ flags. The RP2040 has a fourth machine, and this is a block in which it's never switched
on. -/
structure Block where
  m0 : Machine := {}
  m1 : Machine := {}
  m2 : Machine := {}
  out : BitVec 32 := 0
  dir : BitVec 32 := 0
  irq : BitVec 8 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Machine `m`. -/
def Block.get (b : Block) : Fin 3 → Machine
  | 0 => b.m0
  | 1 => b.m1
  | 2 => b.m2

/-- The block with another machine `m`. -/
def Block.put (b : Block) (m : Fin 3) (a : Machine) : Block :=
  match m with
  | 0 => { b with m0 := a }
  | 1 => { b with m1 := a }
  | 2 => { b with m2 := a }

/-- All machines in one clock. They see the same levels and flags. Each GPIO takes the write of the
highest-numbered machine (3.5.6.1), and a flag that is both set and cleared is set (3.2.7). -/
def Block.machines (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (gpio : BitVec 32) (b : Block) :
    Option Block := do
  let i : Inputs := { gpio, irq := b.irq }
  let (m0, e0) ← b.m0.clock (c 0) 0 mem (on 0) i
  let (m1, e1) ← b.m1.clock (c 1) 1 mem (on 1) i
  let (m2, e2) ← b.m2.clock (c 2) 2 mem (on 2) i
  some {
    m0, m1, m2
    out := Pio.put e2.outMask e2.outData (Pio.put e1.outMask e1.outData (Pio.put e0.outMask e0.outData b.out))
    dir := Pio.put e2.dirMask e2.dirData (Pio.put e1.dirMask e1.dirData (Pio.put e0.dirMask e0.dirData b.dir))
    irq := b.irq &&& ~~~(e0.irqClear ||| e1.irqClear ||| e2.irqClear) ||| (e0.irqSet ||| e1.irqSet ||| e2.irqSet) }

/-- A read of RXFm takes the oldest word out. From an empty FIFO it takes nothing (table 382). -/
def Block.pop (b : Block) (m : Fin 3) : Block :=
  let a := b.get m
  b.put m { a with s := { a.s with rx := a.s.rx.tail } }

/-- A write to TXFm is dropped when the FIFO is full (table 381). A write to SMm_INSTR fills the
latch. It's `none` when the machine is in a delay, has an instruction in the latch or waits in an
`IRQ WAIT` or for an autopush. -/
def Block.write (c : Fin 3 → Config) (b : Block) : Bus → Option Block
  | .push m w =>
      let a := b.get m
      some (if a.s.tx.length < (c m).txDepth then b.put m { a with s := { a.s with tx := a.s.tx ++ [w] } } else b)
  | .pop _ => some b
  | .force m w =>
      let a := b.get m
      if a.s.delay = 0 ∧ a.s.latch = none ∧ ¬ a.s.irqWaiting ∧ ¬ a.s.pushWaiting then
        some (b.put m { a with s := { a.s with latch := some w, forced := true } })
      else none
  | .clearIrq mask => some { b with irq := b.irq &&& ~~~mask }
  | .forceIrq mask => some { b with irq := b.irq ||| mask }

/-- The registers between the pads and the machines, for the 32 GPIOs: two flip-flops for each GPIO,
which are its synchronizer (3.5.6.3), and "a register stage between the input mapping logic and each
state machine" (3.5.6.1). The machines see the last one. The mapping is fixed while a program runs,
so it doesn't matter that this file has it behind the register. -/
structure Inlet where
  sync1 : BitVec 32 := 0
  sync2 : BitVec 32 := 0
  seen : BitVec 32 := 0
  deriving DecidableEq, Repr, Inhabited

/-- One system clock of the registers between the pads and the machines, with the levels `pads` at
the GPIOs. Where a bit of `bypass` is set, INPUT_SYNC_BYPASS takes that GPIO past its
synchronizer. -/
def Inlet.clock (bypass pads : BitVec 32) (i : Inlet) : Inlet := { sync1 := pads, sync2 := i.sync1, seen := put bypass pads i.sync2 }

/-- The registers after a long time with the levels `pads`. -/
def Inlet.still (pads : BitVec 32) : Inlet := ⟨pads, pads, pads⟩

/-- The block as its machines find it in a clock with the access `bus`: a read has been served. -/
def Block.served (b : Block) : Option Bus → Block
  | some (.pop m) => b.pop m
  | _ => b

/-- One system clock of a block, whose machines see the levels `gpio` (`Inlet.seen`), with at most
one access by the system. A read is served before the machines run and a write after them. The
datasheet doesn't give the order inside a clock, and this one is Corollary's.

The new levels and directions are in the output registers `out` and `dir` from the next clock on.
These are the "register stage between each state machine and the pin mapping logic" of 3.5.6.1, so a
pad has its new level one clock after the instruction. -/
def Block.clock (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (gpio : BitVec 32) (bus : Option Bus)
    (b : Block) : Option Block :=
  ((b.served bus).machines c mem on gpio).bind fun b => match bus with
    | some a => b.write c a
    | none => some b

/-- The block after `n` clocks, with the levels `gpio t` and the access `bus t` in clock `t`. -/
def Block.run (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (gpio : Nat → BitVec 32) (bus : Nat → Option Bus)
    (b : Block) : Nat → Option Block
  | 0 => some b
  | n + 1 => (b.run c mem on gpio bus n).bind (Block.clock c mem on (gpio n) (bus n))

end Pio
