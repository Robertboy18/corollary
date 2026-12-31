import Corollary.Chip
import Corollary.Programs.I2c
import Corollary.Programs.Can
import Corollary.Programs.Swd
import Lean.Data.Json

/-!
# Combining a program, host and environment

To test a protocol you need more than the chip. A scenario says what the host does and when, what is
connected to the pins (an I2C device, a CAN node, or just a wire from one pin to another), and how
many clocks to run. The model runs it and writes down what the pins did in each clock and what the
host read. That is a golden trace. The Python test runs the same scenario on the Verilog, through
the real SPI port, and compares the two clock by clock.

We kept the things that can hang on the pins simple on purpose, so that the copies in Python are
short and you can see that they are the same:
* `stimulus`: the pads follow a list of times and levels;
* `loopback`, `loopbackPulled`: a pad follows another pin. An undriven pin reads 1, or 0
  for those that `loopbackPulled` pulls down;
* `i2cSlave`, `canNode`, `swdTarget`: small models of the device at the other end, from
  `Corollary.Programs.I2c`, `Corollary.Programs.Can` and `Corollary.Programs.Swd`.

The scenarios themselves are in `Corollary.Scenarios.*`, one file per protocol.
-/

namespace Corollary

open Lean (Json)

/-! ## Environments -/

/-- What is connected to the pins. -/
inductive Env where
  /-- `(cycle, pads)`: from `cycle` on, the outside world puts `pads` on the pads. -/
  | stimulus (schedule : List (Nat × BitVec 20))
  /-- `(src, dst)`: a wire from pin `src` to pad `dst`. The other pads read 1. -/
  | loopback (pairs : List (Nat × Nat))
  /-- Like `loopback`, but the pins in `low` have a pull-down: they read 0 while nobody drives them,
  as D+ of a low speed USB pair does. -/
  | loopbackPulled (pairs : List (Nat × Nat)) (low : List Nat)
  /-- An I2C device that acknowledges its address and what it is sent, and answers reads with bytes
  from a list. -/
  | i2cSlave (slave : I2cSlave)
  /-- A CAN node behind a transceiver. It listens on `tx`, acknowledges every frame, and the chip
  sees the bus on `rx`. -/
  | canNode (node : CanNode)
  /-- A debug target on SWCLK and SWDIO that answers every request with OK, see
  `Corollary.SwdTarget`. -/
  | swdTarget (target : SwdTarget)
  deriving Repr

/-- The level at a pin if nobody outside drives it: what the chip drives, or 1 (a pull-up) if it
doesn't. -/
def drivenLevel (o : ChipOut) (pin : Nat) : Bool :=
  if pin < 8 then (if o.uioOe.getLsbD pin then o.uioOut.getLsbD pin else true)
  else if pin < 15 then o.uoOut.getLsbD (pin - 8)
  else true

/-- The pads in this clock, from what the chip drives and what is connected to it, and the
environment for the next clock. -/
def Env.pads (env : Env) (cycle : Nat) (o : ChipOut) : BitVec 20 × Env :=
  match env with
  | .stimulus sched =>
      let ext := (sched.filter (fun (c, _) => c ≤ cycle)).foldl (fun _ (_, v) => v) (BitVec.allOnes 20)
      -- a pin that the chip drives shows what it drives
      let pads := (List.range 20).foldl (fun acc p =>
        let lvl := if p < 8 ∧ o.uioOe.getLsbD p then o.uioOut.getLsbD p
                   else if p ≥ 8 ∧ p < 15 then o.uoOut.getLsbD (p - 8)
                   else ext.getLsbD p
        if lvl then acc ||| ((1 : BitVec 20) <<< p) else acc) 0
      (pads, env)
  | .loopback pairs =>
      let pads := (List.range 20).foldl (fun acc p =>
        let lvl :=
          match pairs.find? (fun (_, d) => d = p) with
          | some (src, _) => drivenLevel o src
          | none => drivenLevel o p
        if lvl then acc ||| ((1 : BitVec 20) <<< p) else acc) 0
      (pads, env)
  | .loopbackPulled pairs low =>
      let level (src : Nat) : Bool :=
        if src < 8 ∧ ¬o.uioOe.getLsbD src ∧ src ∈ low then false else drivenLevel o src
      let pads := (List.range 20).foldl (fun acc p =>
        let lvl :=
          match pairs.find? (fun (_, d) => d = p) with
          | some (src, _) => level src
          | none => level p
        if lvl then acc ||| ((1 : BitVec 20) <<< p) else acc) 0
      (pads, env)
  | .i2cSlave m =>
      -- the bus before the target reacts: low if the chip or the target pulls it low
      let sdaChipLow := o.uioOe.getLsbD m.sda ∧ ¬o.uioOut.getLsbD m.sda
      let sclChipLow := o.uioOe.getLsbD m.scl ∧ ¬o.uioOut.getLsbD m.scl
      let sdaLvl := ¬sdaChipLow ∧ ¬m.driveLow
      let sclLvl := ¬sclChipLow
      let m' := m.step sdaLvl sclLvl
      -- the target's new drive applies to this cycle's pad level
      let sdaNow := ¬sdaChipLow ∧ ¬m'.driveLow
      let pads := (List.range 20).foldl (fun acc p =>
        let lvl := if p = m.sda then sdaNow else if p = m.scl then sclLvl else drivenLevel o p
        if lvl then acc ||| ((1 : BitVec 20) <<< p) else acc) 0
      (pads, .i2cSlave m')
  | .canNode m =>
      -- the bus is TXD ANDed with the node's drive, and the node steps on the level before its new
      -- drive, which then applies to this cycle's RXD
      let tx := drivenLevel o m.tx
      let m' := m.step (tx ∧ ¬m.driveLow)
      let bus := tx ∧ ¬m'.driveLow
      let pads := (List.range 20).foldl (fun acc p =>
        let lvl := if p = m.rx then bus else drivenLevel o p
        if lvl then acc ||| ((1 : BitVec 20) <<< p) else acc) 0
      (pads, .canNode m')
  | .swdTarget m =>
      -- SWCLK is an output-only pin, and SWDIO is the host's level while it drives, otherwise the
      -- target's level while it drives, otherwise the pull up
      let clk := drivenLevel o m.swclk
      let hostDrives := o.uioOe.getLsbD m.swdio
      let hostLevel := o.uioOut.getLsbD m.swdio
      let line := if hostDrives then hostLevel else if m.drive then m.level else true
      let m' := m.step clk line
      -- the target's new drive applies to this cycle's pad level
      let now := if hostDrives then hostLevel else if m'.drive then m'.level else true
      let pads := (List.range 20).foldl (fun acc p =>
        let lvl := if p = m.swdio then now else drivenLevel o p
        if lvl then acc ||| ((1 : BitVec 20) <<< p) else acc) 0
      (pads, .swdTarget m')

/-! ## Scenarios -/

/-- A test: what the host does, what is on the pins, and for how long. -/
structure Scenario where
  /-- The name, also of the files in `scenarios/`. -/
  name : String
  /-- How many clocks to run. -/
  cycles : Nat
  /-- What the host does and in which clock, at most one operation in each. -/
  host : List (Nat × HostOp)
  /-- What is connected to the pins. -/
  env : Env
  deriving Repr

/-- What the pins did in one clock. -/
structure TraceRow where
  cycle : Nat
  uioOut : BitVec 8
  uioOe : BitVec 8
  uoOut : BitVec 7
  pads : BitVec 20
  deriving Repr, DecidableEq

/-- What came out of a run. -/
structure Trace where
  /-- The pins, clock by clock. -/
  rows : Array TraceRow := #[]
  /-- What the host read: the clock, the register and the value. -/
  reads : Array (Nat × BitVec 7 × Word) := #[]
  /-- The chip at the end. -/
  final : ChipState := {}

/-- Runs a scenario on the model, from reset. -/
def Scenario.run (sc : Scenario) : Trace := Id.run do
  let mut st : ChipState := {}
  let mut env := sc.env
  let mut tr : Trace := {}
  for cycle in [0:sc.cycles] do
    let o := st.outputs
    let (pads, env') := env.pads cycle o
    env := env'
    tr := { tr with rows := tr.rows.push { cycle, uioOut := o.uioOut, uioOe := o.uioOe,
                                           uoOut := o.uoOut, pads } }
    let op := (sc.host.find? (fun (c, _) => c = cycle)).map (·.2)
    let (st', rd) := st.step pads op
    st := st'
    match op, rd with
    | some (.read a), some v => tr := { tr with reads := tr.reads.push (cycle, a, v) }
    | _, _ => pure ()
  return { tr with final := st }

/-! ## What the host does, and when -/

/-- The register writes that load a firmware into machine `sm`, one every `gap` clocks from `t0` on,
and the first clock that is free afterwards. A real host does the same through SPI: the words, the
settings, the instructions of `init`, and the address to start at. -/
def loadFirmware (sm : Nat) (fw : Programs.Firmware) (initPins : Option PinCtrl)
    (t0 gap : Nat) : List (Nat × HostOp) × Nat := Id.run do
  let initPins := initPins.or fw.initPins
  let mut ops : List (Nat × HostOp) := []
  let mut t := t0
  let push (ops : List (Nat × HostOp)) (t : Nat) (op : HostOp) := ops ++ [(t, op)]
  for (w, a) in fw.words.zipIdx do
    ops := push ops t (.write (Reg.imem (fw.origin + a)) (w.setWidth 32)); t := t + gap
  ops := push ops t (.write (Reg.smClkdiv sm) (clkdivToWord fw.config.clkdiv)); t := t + gap
  ops := push ops t (.write (Reg.smExecCtrl sm) fw.config.exec.toWord); t := t + gap
  ops := push ops t (.write (Reg.smShiftCtrl sm) fw.config.shift.toWord); t := t + gap
  ops := push ops t (.write (Reg.smPinCtrl sm) (initPins.getD fw.config.pins).toWord); t := t + gap
  if fw.config.crcPoly ≠ 0 then
    ops := push ops t (.write (Reg.smCrcPoly sm) fw.config.crcPoly); t := t + gap
  if fw.oeInv ≠ 0 then
    ops := push ops t (.write Reg.gpioOeInv (fw.oeInv.setWidth 32)); t := t + gap
  if fw.outInv ≠ 0 then
    ops := push ops t (.write Reg.gpioOutInv (fw.outInv.setWidth 32)); t := t + gap
  if fw.inInv ≠ 0 then
    ops := push ops t (.write Reg.gpioInInv (fw.inInv.setWidth 32)); t := t + gap
  for op in fw.init do
    ops := push ops t (.write (Reg.smInstr sm) (Reg.instrWord op)); t := t + gap
  if initPins.isSome then
    ops := push ops t (.write (Reg.smPinCtrl sm) fw.config.pins.toWord); t := t + gap
  -- where to start: the wrap target, unless the firmware names another label
  ops := push ops t (.write (Reg.smAddr sm) (BitVec.ofNat 32 fw.entryAddr)); t := t + gap
  return (ops, t)

/-- A write to CTRL at clock `t` that turns on the machines in `mask`. -/
def enableOp (mask : Nat) (t : Nat) : Nat × HostOp :=
  (t, .write Reg.ctrl (BitVec.ofNat 32 mask))

/-- Clocks between two host operations. One SPI transfer has 40 bits with eight clocks of the chip
each, which makes 326 clocks with its framing in the tests. A read takes effect at its eighth clock
edge and a write at its last, so a write has to come at least 582 clocks after a read. 640 leaves
some room. -/
def hostGap : Nat := 640

/-- Clocks between two writes: one SPI transfer (326 clocks) and some room. -/
def writeGap : Nat := 340

/-- What a host does, before it is put on a timeline: a write, a read, or a pause. -/
inductive HostAct where
  | w (a : BitVec 7) (v : Word)
  | r (a : BitVec 7)
  | pause (n : Nat)

/-- Puts actions on a timeline from `t0` on: `writeGap` clocks after each write, `hostGap` after
each read. -/
def schedule (t0 : Nat) (acts : List HostAct) : List (Nat × HostOp) × Nat :=
  acts.foldl (fun (ops, t) act =>
    match act with
    | .w a v => (ops ++ [(t, HostOp.write a v)], t + writeGap)
    | .r a => (ops ++ [(t, HostOp.read a)], t + hostGap)
    | .pause n => (ops, t + n)) ([], t0)

/-! ## Waveforms for a pin -/

/-- A waveform on one pin: from `start` on, each `(level, length)` in turn, and then high. The other
pads stay high. -/
def pinRuns (pin start : Nat) (runs : List (Bool × Nat)) : List (Nat × BitVec 20) :=
  let high : BitVec 20 := BitVec.allOnes 20
  let low : BitVec 20 := high &&& ~~~((1 : BitVec 20) <<< pin)
  let rec go : List (Bool × Nat) → Nat → List (Nat × BitVec 20)
    | [], t => [(t, high)]
    | (level, n) :: rest, t => (t, if level then high else low) :: go rest (t + n)
  go runs start

/-! ## JSON

The files in `firmware/` and `scenarios/`, which the Python tests and the host driver read. -/

/-- A host operation as JSON. -/
def hostOpJson : HostOp → Json
  | .write a v => Json.mkObj [("op", "write"), ("addr", Json.num a.toNat), ("val", Json.num v.toNat)]
  | .read a => Json.mkObj [("op", "read"), ("addr", Json.num a.toNat)]

/-- What is on the pins as JSON. The Python models are set up from this. -/
def envJson : Env → Json
  | .stimulus sched =>
      Json.mkObj [("type", "stimulus"),
        ("schedule", Json.arr (sched.toArray.map fun (c, v) => Json.arr #[Json.num c, Json.num v.toNat]))]
  | .loopback pairs =>
      Json.mkObj [("type", "loopback"),
        ("pairs", Json.arr (pairs.toArray.map fun (s, d) => Json.arr #[Json.num s, Json.num d]))]
  | .loopbackPulled pairs low =>
      Json.mkObj [("type", "loopback"),
        ("pairs", Json.arr (pairs.toArray.map fun (s, d) => Json.arr #[Json.num s, Json.num d])),
        ("low", Json.arr (low.toArray.map fun (p : Nat) => Json.num p))]
  | .i2cSlave m =>
      Json.mkObj [("type", "i2c_slave"), ("sda", Json.num m.sda), ("scl", Json.num m.scl),
        ("read", Json.arr (m.readData.toArray.map fun b => Json.num b.toNat))]
  | .canNode m =>
      Json.mkObj [("type", "can_node"), ("tx", Json.num m.tx), ("rx", Json.num m.rx),
        ("bit_cycles", Json.num m.bitCycles), ("sample_point", Json.num m.samplePoint)]
  | .swdTarget m =>
      Json.mkObj [("type", "swd_target"), ("swclk", Json.num m.swclk), ("swdio", Json.num m.swdio),
        ("read", Json.arr (m.readData.toArray.map fun w => Json.num w.toNat))]

/-- A scenario as JSON. -/
def Scenario.toJson (sc : Scenario) : Json :=
  Json.mkObj [("name", sc.name), ("cycles", Json.num sc.cycles),
    ("host", Json.arr (sc.host.toArray.map fun (c, op) =>
      match hostOpJson op with
      | .obj kvs => Json.obj (kvs.insert "cycle" (Json.num c))
      | j => j)),
    ("env", envJson sc.env)]

/-- A golden trace as JSON. -/
def Trace.toJson (tr : Trace) : Json :=
  Json.mkObj [
    ("rows", Json.arr (tr.rows.map fun r =>
      Json.arr #[Json.num r.cycle, Json.num r.uioOut.toNat, Json.num r.uioOe.toNat,
                 Json.num r.uoOut.toNat, Json.num r.pads.toNat])),
    ("reads", Json.arr (tr.reads.map fun (c, a, v) =>
      Json.arr #[Json.num c, Json.num a.toNat, Json.num v.toNat]))]

/-- A firmware as JSON: the words, the register values and what the host has to do before it starts
the machine. -/
def Programs.Firmware.toJson (name : String) (fw : Programs.Firmware) : Json :=
  Json.mkObj [("name", name),
    ("words", Json.arr (fw.words.toArray.map fun w => Json.num w.toNat)),
    ("config", Json.mkObj [
      ("clkdiv", Json.num (clkdivToWord fw.config.clkdiv).toNat),
      ("execctrl", Json.num fw.config.exec.toWord.toNat),
      ("shiftctrl", Json.num fw.config.shift.toWord.toNat),
      ("pinctrl", Json.num fw.config.pins.toWord.toNat),
      ("crcpoly", Json.num fw.config.crcPoly.toNat)]),
    ("init", Json.arr (fw.init.toArray.map fun op => Json.num (encode { ds := 0, op }).toNat)),
    ("init_pinctrl", match fw.initPins with
      | some pc => Json.num pc.toWord.toNat
      | none => Json.null),
    ("oe_inv", Json.num fw.oeInv.toNat),
    ("out_inv", Json.num fw.outInv.toNat),
    ("in_inv", Json.num fw.inInv.toNat),
    ("entry", Json.num fw.entryAddr),
    ("origin", Json.num fw.origin),
    ("relocatable", Json.bool fw.relocatable),
    ("pins", Json.mkObj (fw.pins.map fun (n, p) => (n, Json.num p))),
    ("wrap", Json.arr #[Json.num fw.config.exec.wrapBottom.toNat, Json.num fw.config.exec.wrapTop.toNat]),
    ("listing", Asm.listing fw.program fw.words)]

end Corollary
