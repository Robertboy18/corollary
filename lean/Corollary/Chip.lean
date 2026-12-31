import Corollary.SM

/-!
# One clock for the whole chip

`ChipState.step` advances all three machines, their shared pins and the host registers by one clock.
This is the model used in the protocol proofs. See `Rtl` for the connection to Verilog.

The SPI port isn't in here. A host access arrives as a finished read or write of one register, which
is also how the Verilog hands it from the SPI port to the rest of the chip.

What happens inside one clock, in this order:
1. A host *read* sees the state before any machine runs. A read of an RX FIFO takes its word out
   here, so if the machine pushes in the same clock, the host still gets the old word.
2. Each machine that is on and whose divider comes around runs one cycle, in the order of their
   numbers. If two write the same pin, the one with the higher number wins.
3. A host *write* takes effect, and the machines see it from the next clock on.
4. The input synchronizer shifts: two registers in a row that each pad goes through, so that a level
   that changes right at a clock edge does no harm.
-/

namespace Corollary

/-- What the host can do in a clock: write a register or read one. -/
inductive HostOp where
  | write (addr : BitVec 7) (value : Word)
  | read (addr : BitVec 7)
  deriving DecidableEq, Repr

/-- Everything that the chip remembers from one clock to the next. -/
structure ChipState where
  /-- The state machines. -/
  sms : Array SMState := Array.replicate numSM {}
  /-- The settings of each machine. -/
  cfgs : Array SMConfig := Array.replicate numSM {}
  /-- The program memory, shared by all machines. -/
  imem : Array (BitVec 16) := Array.replicate imemSize 0
  /-- Which machines are on. -/
  enabled : BitVec 4 := 0
  /-- The pins and the interrupt flags. -/
  shared : Shared := {}
  /-- The inverters at the pins. -/
  gpio : GpioCfg := {}
  /-- First stage of the synchronizer: the pads one clock ago. -/
  sync1 : BitVec 20 := 0
  /-- Second stage, and what the machines see. -/
  sync2 : BitVec 20 := 0
  deriving Repr, Inhabited

/-- What the chip does to its pins, without the host's SPI port. -/
structure ChipOut where
  /-- The values on `uio[7:0]`. -/
  uioOut : BitVec 8
  /-- Which of `uio[7:0]` the chip drives. -/
  uioOe : BitVec 8
  /-- The values on `uo_out[7:1]`, which are GPIO 8 to 14. -/
  uoOut : BitVec 7
  deriving DecidableEq, Repr

namespace ChipState

/-- State machine `i`. -/
def sm (st : ChipState) (i : Nat) : SMState := st.sms.getD i {}
/-- The settings of machine `i`. -/
def cfg (st : ChipState) (i : Nat) : SMConfig := st.cfgs.getD i {}
/-- The chip with another state for machine `i`. -/
def setSM (st : ChipState) (i : Nat) (s : SMState) : ChipState := { st with sms := st.sms.setIfInBounds i s }
/-- The chip with other settings for machine `i`. -/
def setCfg (st : ChipState) (i : Nat) (c : SMConfig) : ChipState :=
  { st with cfgs := st.cfgs.setIfInBounds i c }

/-- The program memory as a function of the address. -/
def imemFn (st : ChipState) (a : BitVec 5) : BitVec 16 := st.imem.getD a.toNat 0

/-- The pads after the synchronizer and the input inverters. -/
def padsSeen (st : ChipState) : BitVec 20 := st.sync2 ^^^ st.gpio.inInv

/-- What a program sees at each pin: the pad if it can be an input, the driven value if it's an
output only, and zero if there is no such pin. -/
def pinsView (st : ChipState) : Word :=
  (st.padsSeen.setWidth 32 &&& Pins.padReadable) |||
    (st.shared.pinsOut &&& (Pins.existing &&& ~~~Pins.padReadable))

/-- What the pins do in this state. -/
def outputs (st : ChipState) : ChipOut :=
  { uioOut := st.shared.pinsOut.extractLsb' 0 8 ^^^ st.gpio.outInv.extractLsb' 0 8
    uioOe := st.shared.pinsDir.extractLsb' 0 8 ^^^ st.gpio.oeInv
    uoOut := st.shared.pinsOut.extractLsb' 8 7 ^^^ st.gpio.outInv.extractLsb' 8 7 }

/-! ## The registers that the host sees

`docs/REGISTERS.md` describes them one by one. -/

/-- Four flags as four bits, the one of machine 0 at the bottom. -/
private def nibbleFlags (f : Nat → Bool) : BitVec 4 :=
  (BitVec.ofBool (f 3)) ++ (BitVec.ofBool (f 2)) ++ (BitVec.ofBool (f 1)) ++ (BitVec.ofBool (f 0))

/-- FSTAT. Four flags each for RX full (bits 3:0), RX empty (11:8), TX full (19:16) and TX empty
(27:24). -/
def fstat (st : ChipState) : Word :=
  ((0 : BitVec 4) ++ nibbleFlags (fun i => (st.sm i).tx.isEmpty) ++
    (0 : BitVec 4) ++ nibbleFlags (fun i => (st.sm i).tx.isFull) ++
    (0 : BitVec 4) ++ nibbleFlags (fun i => (st.sm i).rx.isEmpty) ++
    (0 : BitVec 4) ++ nibbleFlags (fun i => (st.sm i).rx.isFull))

/-- FDEBUG. Four flags each for RX stall (bits 3:0), RX underflow (11:8), TX overflow (19:16) and TX
stall (27:24). -/
def fdebug (st : ChipState) : Word :=
  ((0 : BitVec 4) ++ nibbleFlags (fun i => (st.sm i).txStall) ++
    (0 : BitVec 4) ++ nibbleFlags (fun i => (st.sm i).txOver) ++
    (0 : BitVec 4) ++ nibbleFlags (fun i => (st.sm i).rxUnder) ++
    (0 : BitVec 4) ++ nibbleFlags (fun i => (st.sm i).rxStall))

/-- FLEVEL. The FIFO levels, four bits each: TX of machine 0 (bits 3:0), its RX (7:4), TX of machine
1 (11:8), and so on. -/
def flevel (st : ChipState) : Word :=
  let lvl (i : Nat) : BitVec 8 :=
    BitVec.ofNat 4 (st.sm i).rx.level ++ BitVec.ofNat 4 (st.sm i).tx.level
  lvl 3 ++ lvl 2 ++ lvl 1 ++ lvl 0

/-- The machine and the register that an address in the machines' part of the map means. -/
def smOfAddr (a : BitVec 7) : Option (Nat × Nat) :=
  if a.toNat < 0x20 ∨ a.toNat ≥ 0x40 then none
  else
    let off := a.toNat - 0x20
    some (off / 8, off % 8)

/-- What a read returns, and the chip afterwards. Only a read of an RX FIFO changes anything: it
takes the word out, or notes that there was none. -/
def hostRead (st : ChipState) (a : BitVec 7) : Word × ChipState :=
  if a = Reg.ctrl then (st.enabled.setWidth 32, st)
  else if a = Reg.fstat then (st.fstat, st)
  else if a = Reg.fdebug then (st.fdebug, st)
  else if a = Reg.flevel then (st.flevel, st)
  else if a = Reg.irq then (st.shared.irq.setWidth 32, st)
  else if a = Reg.gpioIn then (st.padsSeen.setWidth 32, st)
  else if a = Reg.gpioOut then (st.shared.pinsOut &&& Pins.existing, st)
  else if a = Reg.gpioOe then ((st.shared.pinsDir.extractLsb' 0 8).setWidth 32, st)
  else if a = Reg.gpioOeInv then (st.gpio.oeInv.setWidth 32, st)
  else if a = Reg.gpioOutInv then (st.gpio.outInv.setWidth 32, st)
  else if a = Reg.gpioInInv then (st.gpio.inInv.setWidth 32, st)
  else if a = Reg.id then (Reg.idValue, st)
  else if a = Reg.version then (Reg.versionValue, st)
  else if a.toNat ≥ 0x14 ∧ a.toNat < 0x18 then
    let i := a.toNat - 0x14
    let s := st.sm i
    if s.rx.isEmpty then (0, st.setSM i { s with rxUnder := true })
    else (s.rx.peek, st.setSM i { s with rx := s.rx.drop })
  else
    match smOfAddr a with
    | some (i, 0) => (clkdivToWord (st.cfg i).clkdiv, st)
    | some (i, 1) =>
        ((st.cfg i).exec.toWord ||| ((BitVec.ofBool (st.sm i).stalled).setWidth 32 <<< 31), st)
    | some (i, 2) => ((st.cfg i).shift.toWord, st)
    | some (i, 3) =>
        let s := st.sm i
        (s.pc.setWidth 32 ||| (BitVec.ofNat 32 s.isrCnt <<< 8) ||| (BitVec.ofNat 32 s.osrCnt <<< 16), st)
    | some (i, 4) =>
        (((st.sm i).currentWord { pinsIn := 0, imem := st.imemFn }).setWidth 32, st)
    | some (i, 5) => ((st.cfg i).pins.toWord, st)
    | some (i, 6) => ((st.cfg i).crcPoly, st)
    | some (i, 7) => ((st.sm i).crc, st)
    | _ => (0, st)

/-- The chip after a write to a register. -/
def hostWrite (st : ChipState) (a : BitVec 7) (v : Word) : ChipState :=
  if a = Reg.ctrl then
    let st := { st with enabled := v.extractLsb' 0 4 }
    let restart := v.extractLsb' 4 4
    let clkRestart := v.extractLsb' 8 4
    (List.range numSM).foldl (fun st i =>
      let s := st.sm i
      let s := if restart.getLsbD i then s.restart else s
      let s := if clkRestart.getLsbD i then { s with divCount := 0 } else s
      st.setSM i s) st
  else if a = Reg.fdebug then
    (List.range numSM).foldl (fun st i =>
      let s := st.sm i
      st.setSM i { s with
        rxStall := s.rxStall && !v.getLsbD i
        rxUnder := s.rxUnder && !v.getLsbD (8 + i)
        txOver := s.txOver && !v.getLsbD (16 + i)
        txStall := s.txStall && !v.getLsbD (24 + i) }) st
  else if a = Reg.irq then
    { st with shared := { st.shared with irq := st.shared.irq &&& ~~~(v.extractLsb' 0 8) } }
  else if a = Reg.irqForce then
    { st with shared := { st.shared with irq := st.shared.irq ||| v.extractLsb' 0 8 } }
  else if a = Reg.gpioOeInv then { st with gpio := { st.gpio with oeInv := v.extractLsb' 0 8 } }
  else if a = Reg.gpioOutInv then { st with gpio := { st.gpio with outInv := v.extractLsb' 0 15 } }
  else if a = Reg.gpioInInv then { st with gpio := { st.gpio with inInv := v.extractLsb' 0 20 } }
  else if a.toNat ≥ 0x10 ∧ a.toNat < 0x14 then
    let i := a.toNat - 0x10
    let s := st.sm i
    if s.tx.isFull then st.setSM i { s with txOver := true }
    else st.setSM i { s with tx := s.tx.push v }
  else if a.toNat ≥ 0x40 ∧ a.toNat < 0x60 then
    { st with imem := st.imem.setIfInBounds (a.toNat - 0x40) (v.extractLsb' 0 16) }
  else
    match smOfAddr a with
    | some (i, 0) => st.setCfg i { st.cfg i with clkdiv := clkdivOfWord v }
    | some (i, 1) => st.setCfg i { st.cfg i with exec := ExecCtrl.ofWord v }
    | some (i, 2) => st.setCfg i { st.cfg i with shift := ShiftCtrl.ofWord v }
    | some (i, 3) => st.setSM i { st.sm i with pc := v.extractLsb' 0 5 }
    | some (i, 4) =>
        st.setSM i { st.sm i with execPending := some (v.extractLsb' 0 16), hostExec := true }
    | some (i, 5) => st.setCfg i { st.cfg i with pins := PinCtrl.ofWord v }
    | some (i, 6) => st.setCfg i { st.cfg i with crcPoly := v }
    | some (i, 7) => st.setSM i { st.sm i with crc := v }
    | _ => st

/-! ## One clock -/

/-- One clock of machine `i`: it runs if its divider comes around or if the host has given it an
instruction, and then the divider counts on. -/
def stepSM (st : ChipState) (view : Word) (i : Nat) : ChipState :=
  let s := st.sm i
  let cfg := st.cfg i
  let en := st.enabled.getLsbD i
  let divHit := en && s.divCount = 0
  let env : SMEnv := { pinsIn := view, imem := st.imemFn }
  let (s, sh) :=
    if s.hostExec || divHit then SM.tick cfg i env st.shared s else (s, st.shared)
  let divCount :=
    if en then (if s.divCount = 0 then cfg.div - 1 else s.divCount - 1) else s.divCount
  { (st.setSM i { s with divCount := divCount }) with shared := sh }

/-- One clock of the chip. `pads` are the levels at GPIO 0 to 19 in this clock and `op` is what the
host does, if it does anything. The result has the word that a read returned. -/
def step (st : ChipState) (pads : BitVec 20) (op : Option HostOp) : ChipState × Option Word :=
  let (readVal, st) :=
    match op with
    | some (.read a) => let (v, st) := st.hostRead a; (some v, st)
    | _ => (none, st)
  let view := st.pinsView
  let st := (List.range numSM).foldl (fun st i => st.stepSM view i) st
  let st :=
    match op with
    | some (.write a v) => st.hostWrite a v
    | _ => st
  ({ st with sync2 := st.sync1, sync1 := pads }, readVal)

end ChipState

end Corollary
