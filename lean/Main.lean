import Corollary.Programs.Emitted
import Corollary.Tick
import Corollary.Scenarios.Uart
import Corollary.Scenarios.Spi
import Corollary.Scenarios.I2c
import Corollary.Scenarios.HostRegs
import Corollary.Scenarios.Ps2
import Corollary.Scenarios.Jtag
import Corollary.Scenarios.Ws2812
import Corollary.Scenarios.Fuzz
import Corollary.Scenarios.Can
import Corollary.Scenarios.Swd
import Corollary.Scenarios.Usb
import Corollary.Scenarios.Regression
import Corollary.Scenarios.Crc
import Corollary.Scenarios.Edges
import Corollary.Scenarios.Nec

/-!
# Running `corollary`

You can run the same model we use in the proofs.

* `corollary emit <dir>` writes the firmware, its listings, the scenarios and the golden traces,
  which the tests of the Verilog and the host driver read.
* `corollary run <name>` runs one scenario and prints what happened.
* `corollary fuzz <seed0> <count> <dir>` writes `count` random scenarios with their traces, much
  wilder than the committed ones (`Wide.scenario`). `test/test.py` runs them with
  `COROLLARY_SCENARIOS=<dir>`. They aren't committed.
* `corollary tick <seed> <count> <file>` writes random machine states with the result of one clock
  (`Corollary.Tick`), for `test/tick`.
-/

open Corollary

/-- Writes JSON to a file, on one line. -/
def writeJson (path : System.FilePath) (j : Lean.Json) : IO Unit :=
  IO.FS.writeFile path (j.compress ++ "\n")

/-- A 16-bit word as four hexadecimal digits. -/
def hex4 (w : BitVec 16) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  "".pushn '0' (4 - s.length) ++ s

/-! ## Random scenarios without end (`corollary fuzz`)

`Corollary.scFuzz` makes the six random scenarios that are committed. `Wide.scenario` is the bigger
sibling, for as many seeds as you have patience for. It goes further in these ways:
* The host does 64 things while the machines run and not 12. It writes every register that can be
  written (also program memory, settings and inverters of machines that are running, and the bits
  that turn machines on or restart them) and reads thirteen.
* Three operations in four are moved to a clock in which their machine executes something, if there
  is one within 256 clocks. That is where mistakes hide.
* Operations come as fast as the SPI port allows, plus 0 to 15 clocks.
* Pin groups and the jump pin are on any of the 20 pins, and one time in four on any of the 32 pin
  numbers.
* Dividers go up to 600, and one time in twenty it's any 16-bit value.
* 32-bit values use bit 31 as well (`Rng.below` only gives 31 bits).
* For half of the seeds the machines are on before their settings and the program are written. -/

namespace Wide

/-- Clocks from the start of an SPI transfer until its write takes effect. -/
def writeOff : Nat := 319
/-- Clocks from the start of an SPI transfer until its read takes effect. -/
def readOff : Nat := 63
/-- Clocks that one SPI transfer takes. These three numbers are `WRITE_STROBE_OFF`,
`READ_STROBE_OFF` and `TXN_LEN` in `test/test.py`. -/
def txnLen : Nat := 326

/-- How many things the host does while the machines run. -/
def runOps : Nat := 64

/-- What the generator remembers. The model runs along while the schedule is written, so that an
operation can be put into a clock in which a machine executes something. -/
structure State where
  /-- The random numbers. -/
  rng : Rng
  /-- The chip before clock number `cycle`. -/
  st : ChipState := {}
  /-- The clock that we are at. -/
  cycle : Nat := 0
  /-- The levels that the outside world puts on the pads. -/
  ext : BitVec 20 := BitVec.allOnes 20
  /-- The clock in which the levels from outside change next. -/
  nextStim : Nat := 0
  /-- All changes of the pads so far. -/
  stim : Array (Nat × BitVec 20) := #[]
  /-- All host operations so far. -/
  ops : Array (Nat × HostOp) := #[]
  /-- The first clock in which the SPI port is free again. -/
  free : Nat := 8

/-- A step of the generator. -/
abbrev M := StateM State

/-- Draws random numbers. -/
def rnd {α : Type} (g : Gen α) : M α :=
  modifyGet fun z => let p := Id.run (StateT.run g z.rng); (p.1, { z with rng := p.2 })

/-- Runs the model for one clock with `op`. The pads take new random levels every 3 to 62 clocks. -/
def step (op : Option HostOp) : M Unit := do
  let z ← get
  if z.cycle = z.nextStim then
    let ext ← rnd (Gen.bits 20)
    let gap ← rnd (Gen.below 60)
    modify fun z =>
      { z with ext := ext, nextStim := z.cycle + 3 + gap, stim := z.stim.push (z.cycle, ext) }
  modify fun z =>
    let pads := ((Env.stimulus [(0, z.ext)]).pads z.cycle z.st.outputs).1
    { z with st := (z.st.step pads op).1, cycle := z.cycle + 1 }

/-- Does machine `i` execute an instruction in this clock? It does if the host has given it one, or
if it is on, its divider comes around and no delay is left. -/
def executes (st : ChipState) (i : Nat) : Bool :=
  let s := st.sm i
  s.hostExec || (st.enabled.getLsbD i && s.divCount == 0 && s.delay == 0)

/-- Puts `op` into the first clock that the SPI port allows, plus 0 to 15. With a machine `sm` that
is on and whose divider comes around within 256 clocks, it waits up to 256 clocks longer for one in
which the machine executes something, so that the operation and an instruction meet. -/
def emit (sm : Option Nat) (op : HostOp) : M Unit := do
  let off := match op with
    | .write .. => writeOff
    | .read .. => readOff
  let jitter ← rnd (Gen.below 16)
  let z ← get
  let first := max z.cycle (z.free + off) + jitter
  for _ in [z.cycle:first] do
    step none
  match sm with
  | some i =>
      let st := (← get).st
      if st.enabled.getLsbD i ∧ (st.sm i).divCount ≤ 256 then
        for _ in [0:256] do
          if executes (← get).st i then break
          step none
  | none => pure ()
  modify fun z => { z with ops := z.ops.push (z.cycle, op), free := z.cycle - off + txnLen }
  step (some op)

/-- Random settings for a machine that is going to run. The divider is 1 to 4 twelve times in
twenty, 5 to 40 five times, 41 to 600 twice, and any 16 bits once (0 too). Three times in four the
settings are sane: the program wraps upwards over at least four instructions, and the jump pin and
the pin groups start on pins that exist. Otherwise they are uniform. Half of the time side-set has
at most two bits. The rest is uniform. -/
def config : Gen SMConfig := do
  let c ← Gen.config
  let kind ← Gen.below 20
  let d ← Gen.below 560
  let sane ← Gen.chance 3 4
  let narrow ← Gen.chance 1 2
  let clkdiv : BitVec 16 :=
    if kind = 0 then c.clkdiv
    else if kind < 3 then BitVec.ofNat 16 (41 + d)
    else if kind < 8 then BitVec.ofNat 16 (5 + d % 36)
    else BitVec.ofNat 16 (1 + d % 4)
  let lo := min c.exec.wrapBottom.toNat c.exec.wrapTop.toNat
  let hi := max (max c.exec.wrapBottom.toNat c.exec.wrapTop.toNat) (min 31 (lo + 3))
  let real (b : BitVec 5) : BitVec 5 := BitVec.ofNat 5 (b.toNat % 20)
  let exec : ExecCtrl :=
    if sane then
      { c.exec with wrapBottom := BitVec.ofNat 5 lo, wrapTop := BitVec.ofNat 5 hi,
                    jmpPin := real c.exec.jmpPin }
    else c.exec
  let pins : PinCtrl :=
    if sane then
      { c.pins with outBase := real c.pins.outBase, setBase := real c.pins.setBase,
                    sidesetBase := real c.pins.sidesetBase, inBase := real c.pins.inBase }
    else c.pins
  let pins : PinCtrl :=
    if narrow then { pins with sidesetCount := BitVec.ofNat 3 (pins.sidesetCount.toNat % 3) }
    else pins
  return { c with clkdiv := clkdiv, exec := exec, pins := pins }

/-- A random operation for machine `i`. Out of 28: a TX push 3, an RX pop 3, an executed instruction
3, raising interrupts 1 and clearing them 1, CTRL 2 (three times in four with all machines on; the
restart bits are uniform), clearing FDEBUG 1, the program counter 1, the CRC register 1, program
memory 2, a settings register 1, an inverter 1, and a read of one of twelve other registers 8. -/
def hostOp (i : Nat) : Gen HostOp := do
  let v ← Gen.bits 32
  let w ← Gen.word
  let ins ← Gen.instr false
  let c ← config
  let kind ← Gen.below 28
  let sub ← Gen.below 60
  let allOn ← Gen.chance 3 4
  let op : HostOp :=
    match kind with
    | 0 | 1 | 2 => .write (Reg.txf i) w
    | 3 | 4 | 5 => .read (Reg.rxf i)
    | 6 | 7 | 8 => .write (Reg.smInstr i) (ins.setWidth 32)
    | 9 => .write Reg.irqForce v
    | 10 => .write Reg.irq v
    | 11 | 12 => .write Reg.ctrl (if allOn then v ||| 0xF else v)
    | 13 => .write Reg.fdebug v
    | 14 => .write (Reg.smAddr i) v
    | 15 => .write (Reg.smCrc i) w
    | 16 | 17 => .write (Reg.imem (sub % imemSize)) (ins.setWidth 32)
    | 18 =>
        match sub % 5 with
        | 0 => .write (Reg.smClkdiv i) (clkdivToWord c.clkdiv)
        | 1 => .write (Reg.smExecCtrl i) c.exec.toWord
        | 2 => .write (Reg.smShiftCtrl i) c.shift.toWord
        | 3 => .write (Reg.smPinCtrl i) c.pins.toWord
        | _ => .write (Reg.smCrcPoly i) c.crcPoly
    | 19 =>
        match sub % 3 with
        | 0 => .write Reg.gpioOeInv v
        | 1 => .write Reg.gpioOutInv v
        | _ => .write Reg.gpioInInv v
    | _ =>
        .read ([Reg.fstat, Reg.fdebug, Reg.flevel, Reg.irq, Reg.gpioIn, Reg.gpioOut, Reg.gpioOe,
                Reg.ctrl, Reg.smAddr i, Reg.smInstr i, Reg.smExecCtrl i, Reg.smCrc i].getD
                (sub % 12) Reg.fstat)
  return op

/-- The random scenario of a seed. Every machine gets random settings and a random program counter,
then come the three inverters, 32 random program words and one TX word for each machine. The
machines are turned on before all of this for half of the seeds, and after it for the others. Then
the host does `runOps` random things, three in four of them in a clock in which their machine
executes something, and at the end it reads IRQ, FLEVEL, FDEBUG, GPIO_OUT and every machine's
SMn_ADDR and SMn_CRC. The pads keep changing all the time. -/
def scenario (seed : Nat) : Scenario :=
  let build : M Unit := do
    let live ← rnd (Gen.chance 1 2)
    let enable : HostOp := .write Reg.ctrl 0xF
    if live then emit none enable
    for i in [0:numSM] do
      let c ← rnd config
      let pc ← rnd (Gen.bits 32)
      for op in [HostOp.write (Reg.smClkdiv i) (clkdivToWord c.clkdiv),
                 .write (Reg.smExecCtrl i) c.exec.toWord,
                 .write (Reg.smShiftCtrl i) c.shift.toWord,
                 .write (Reg.smPinCtrl i) c.pins.toWord,
                 .write (Reg.smCrcPoly i) c.crcPoly,
                 .write (Reg.smAddr i) pc] do
        emit none op
    for a in [Reg.gpioOeInv, Reg.gpioOutInv, Reg.gpioInInv] do
      let v ← rnd (Gen.bits 32)
      emit none (.write a v)
    for a in [0:imemSize] do
      let w ← rnd (Gen.instr false)
      emit none (.write (Reg.imem a) (w.setWidth 32))
    for i in [0:numSM] do
      let w ← rnd Gen.word
      emit none (.write (Reg.txf i) w)
    if !live then emit none enable
    for _ in [0:runOps] do
      let i ← rnd (Gen.below numSM)
      let op ← rnd (hostOp i)
      let align ← rnd (Gen.chance 3 4)
      emit (if align then some i else none) op
    for a in [Reg.irq, Reg.flevel, Reg.fdebug, Reg.gpioOut] do
      emit none (.read a)
    for i in [0:numSM] do
      emit none (.read (Reg.smAddr i))
      emit none (.read (Reg.smCrc i))
  let z := (Id.run (StateT.run build { rng := Tick.draw seed })).2
  { name := s!"wide{seed}", cycles := max z.cycle z.free + 16, host := z.ops.toList,
    env := .stimulus z.stim.toList }

end Wide

/-- All scenarios that are committed. -/
def allScenarios : List Scenario :=
  uartScenarios ++ spiScenarios ++ i2cScenarios ++ hostRegsScenarios ++ ps2Scenarios ++
    jtagScenarios ++ ws2812Scenarios ++ fuzzScenarios ++ canScenarios ++ swdScenarios ++
    usbScenarios ++ crcScenarios ++ regressionScenarios ++ edgesScenarios ++ necScenarios

/-- `corollary emit`: writes everything in `firmware/` and `scenarios/`. -/
def emit (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (dir / "firmware")
  IO.FS.createDirAll (dir / "scenarios")
  for (name, fw) in Programs.allFirmware do
    writeJson (dir / "firmware" / (name ++ ".json")) (Programs.Firmware.toJson name fw)
    IO.FS.writeFile (dir / "firmware" / (name ++ ".lst"))
      (s!"; {name}\n" ++ Asm.listing fw.program fw.words ++ "\n")
    -- the whole program memory, one word per line, filled up with zeros
    let words := List.replicate fw.origin 0 ++ fw.words ++ List.replicate (32 - fw.origin - fw.words.length) 0
    IO.FS.writeFile (dir / "firmware" / (name ++ ".hex"))
      (String.intercalate "\n" (words.map hex4) ++ "\n")
    IO.println s!"firmware {name}: {fw.words.length} words"
  for sc in allScenarios do
    let tr := sc.run
    writeJson (dir / "scenarios" / (sc.name ++ ".json")) sc.toJson
    writeJson (dir / "scenarios" / (sc.name ++ ".trace.json")) tr.toJson
    let readsTxt := tr.reads.toList.map fun (c, a, v) =>
      s!"  cycle {c} read 0x{String.ofList (Nat.toDigits 16 a.toNat)} = 0x{String.ofList (Nat.toDigits 16 v.toNat)}"
    IO.println s!"scenario {sc.name}: {sc.cycles} cycles, {sc.host.length} host ops"
    for line in readsTxt do IO.println line

/-- `corollary fuzz`: writes the random scenarios of the seeds `seed0` to `seed0 + count - 1` and
their golden traces to `dir`. -/
def fuzz (seed0 count : Nat) (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for seed in [seed0:seed0 + count] do
    let sc := Wide.scenario seed
    writeJson (dir / (sc.name ++ ".json")) sc.toJson
    writeJson (dir / (sc.name ++ ".trace.json")) sc.run.toJson
    IO.println s!"scenario {sc.name}: {sc.cycles} cycles, {sc.host.length} host ops"

/-- Reads the command line and does one of the four things. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit", dir] => emit dir; return 0
  | ["run", name] =>
      match allScenarios.find? (·.name = name) with
      | some sc =>
          let tr := sc.run
          IO.println s!"{sc.name}: {tr.rows.size} cycles"
          for (c, a, v) in tr.reads do
            IO.println s!"  cycle {c} read 0x{String.ofList (Nat.toDigits 16 a.toNat)} = 0x{String.ofList (Nat.toDigits 16 v.toNat)}"
          -- when `uio[7:0]` changes, for a look at the waveform
          let mut last : Option (BitVec 8 × BitVec 8) := none
          let mut n := 0
          for r in tr.rows do
            if last ≠ some (r.uioOut, r.uioOe) ∧ n < 400 then
              IO.println s!"  c{r.cycle}: uio_out={r.uioOut.toNat} oe={r.uioOe.toNat} pads={r.pads.toNat}"
              last := some (r.uioOut, r.uioOe)
              n := n + 1
          return 0
      | none => IO.eprintln s!"unknown scenario {name}"; return 1
  | ["fuzz", seed0, count, dir] =>
      match seed0.toNat?, count.toNat? with
      | some s, some n => fuzz s n dir; return 0
      | _, _ => IO.eprintln "usage: corollary fuzz <seed0> <count> <dir>"; return 2
  | ["tick", seed, count, file] =>
      match seed.toNat?, count.toNat? with
      | some s, some n => Tick.write s n file; return 0
      | _, _ => IO.eprintln "usage: corollary tick <seed> <count> <file>"; return 2
  | _ =>
      IO.eprintln ("usage: corollary emit <dir> | corollary run <scenario> | " ++
        "corollary fuzz <seed0> <count> <dir> | corollary tick <seed> <count> <file>")
      return 2
