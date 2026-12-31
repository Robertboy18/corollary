import Corollary.Programs

/-!
# Sharing two I2C wires

I2C has a data line (SDA) and a clock line (SCL), both pulled up by a resistor. Nobody ever drives
them high: a device pulls a line low or lets go of it. A transfer begins with START (SDA falls while
SCL is high) and ends with STOP (SDA rises while SCL is high). In between come bytes, the highest
bit first, and after each byte the receiver pulls SDA low for one clock to say that it got it (ACK).
The controller begins every transfer and gives the clock, and the target is the device whose address
it calls. Older texts say master and slave, and so do a few names in the code.

In this file are the I2C controller of the RP2040 PIO examples (BSD-3-Clause, Raspberry Pi (Trading)
Ltd), a variant of it for fast mode on the Tiny Tapeout I2C Pmod, the small table that makes START
and STOP, the functions with which a host builds its words, and the model of a device that the
scenarios and theorems talk to.
-/

namespace Corollary.Programs

open Corollary.Asm

/-! ## The controller from the pico-examples

Both pins always drive zero and the program only switches their directions, with the output enables
inverted. That makes them open-drain: a 0 pulls the line low and a 1 lets go of it.

The host sends records in the top half of a FIFO word:

    [15:10] instr count | [9] final | [8:1] data | [0] nak

A record with an instruction count that isn't zero means that the next count+1 words are
instructions, which the machine executes. That is how START, STOP and repeated START are made.

`i2cProgram` is the program of the pico-examples, word for word. It reads SCL with `wait 1 pin, 1`,
one pin above SDA, so SCL has to be SDA + 1. On both I2C rows of the Tiny Tapeout Pmod it is the
other way around, so no setting of the pins puts this program there. It stays on GPIO 5 and 6, and
`i2cFastProgram` below is the one for a Pmod. -/

/-- SDA of `i2cProgram`. -/
def i2cSda : Nat := 5
/-- The machine that the controller runs on in the scenarios and proofs. -/
def i2cSm : Nat := 1
/-- SCL of `i2cProgram`. -/
def i2cScl : Nat := 6

/-- The controller of the pico-examples, 32 execution cycles per clock of SCL. -/
def i2cProgram : Program :=
  { name := "i2c", sidesetCount := 1, sidesetOpt := true, sidesetPindirs := true
    wrapTarget := some "entry_point", wrap := some "wrap_end"
    lines :=
      [ { label := some "do_nack", stmt := .jmp .decY "entry_point" }
      , { stmt := .irq false true 0 true }
      , { label := some "do_byte", stmt := .set .x 7 }
      , { label := some "bitloop", stmt := .out .pindirs 1, delay := 7 }
      , { stmt := .nop, side := some 1, delay := 2 }
      , { stmt := .wait true .pin 1, delay := 4 }
      , { stmt := .in_ .pins 1, delay := 7 }
      , { stmt := .jmp .decX "bitloop", side := some 0, delay := 7 }
      , { stmt := .out .pindirs 1, delay := 7 }
      , { stmt := .nop, side := some 1, delay := 7 }
      , { stmt := .wait true .pin 1, delay := 7 }
      , { stmt := .jmp .pin "do_nack", side := some 0, delay := 2 }
      , { label := some "entry_point", stmt := .out .x 6 }
      , { stmt := .out .y 1 }
      , { stmt := .jmp .notX "do_byte" }
      , { stmt := .out .null 32 }
      , { label := some "do_exec", stmt := .out .exec 16 }
      , { label := some "wrap_end", stmt := .jmp .decX "do_exec" } ] }

/-- An I2C controller program on its pins. SDA is the pin of `out`, `set`, `in` and `jmp pin`, and
SCL is the side-set pin. The two have to be neighbours. -/
def i2cFirmware (p : Program) (sda scl div : Nat) : Firmware :=
  let pins : PinCtrl :=
    { outBase := BitVec.ofNat 5 sda, outCount := 1
      setBase := BitVec.ofNat 5 sda, setCount := 1
      inBase := BitVec.ofNat 5 sda
      sidesetBase := BitVec.ofNat 5 scl, sidesetCount := 1 }
  { program := p
    config := withWrap p
      { clkdiv := BitVec.ofNat 16 div
        exec := { sideEn := true, sidePindir := true, jmpPin := BitVec.ofNat 5 sda }
        shift := { outShiftRight := false, inShiftRight := false
                   autopull := true, autopush := true
                   pullThresh := 16, pushThresh := 8 }
        pins := pins }
    -- For these two the SET pins are SDA and SCL together: both drive zero and both are let go
    -- (direction 1, with the enables inverted).
    init := [ .set .pins 0, .set .pindirs 3 ]
    initPins := some { pins with setBase := BitVec.ofNat 5 (min sda scl), setCount := 2 }
    oeInv := (1 <<< sda) ||| (1 <<< scl)
    pins := [("sda", sda), ("scl", scl)] }

/-- The controller of the pico-examples on GPIO 5 and 6. -/
def i2c (div : Nat) : Firmware := i2cFirmware i2cProgram i2cSda i2cScl div

/-! ## Our variant for fast mode

The program above spends 32 execution cycles on a period of SCL, 16 low and 16 high, and the
shortest low phase, between two bytes, has 15. At divider 2 from 25 MHz that is 390.6 kHz with SCL
low for 1.2 us, and fast mode asks for at least 1.3 us. So `i2cFastProgram` keeps the period and the
records and moves some delay from the high phase to the low one: 18 cycles low and 14 high. At
divider 2 SCL is then low for 1.44 us and high for 1.12 us (`Corollary.Proofs.I2cFast`). Two more
things are different:

* SDA is sampled by the instruction that pulls SCL low (`in pins, 1 side 0`), as the original
  already does for the acknowledge bit with `jmp pin`. What it reads is the level at the pad two
  core clocks before SCL falls.
* SCL is read by its GPIO number (`wait 1 gpio`), so that it can be the pin below SDA, as on the
  Tiny Tapeout I2C Pmod: SCL on `uio[2]`, SDA on `uio[3]`.

START, STOP and the host's records are the same as for `i2cProgram`. -/

/-- SCL of `i2cFastProgram`. -/
def i2cFastScl : Nat := 2
/-- SDA of `i2cFastProgram`. -/
def i2cFastSda : Nat := 3

/-- The fast mode controller: 18 execution cycles low, 14 high. -/
def i2cFastProgram : Program :=
  { name := "i2c_fast", sidesetCount := 1, sidesetOpt := true, sidesetPindirs := true
    wrapTarget := some "entry_point", wrap := some "wrap_end"
    lines :=
      [ { label := some "do_nack", stmt := .jmp .decY "entry_point" }
      , { stmt := .irq false true 0 true }
      , { label := some "do_byte", stmt := .set .x 7 }
      , { label := some "bitloop", stmt := .out .pindirs 1, delay := 7 }      -- data, SCL low
      , { stmt := .nop, side := some 1, delay := 5 }                          -- SCL released
      , { stmt := .wait true .gpio i2cFastScl, delay := 7 }                   -- clock stretching
      , { stmt := .in_ .pins 1, side := some 0, delay := 1 }                  -- sample, SCL low
      , { stmt := .jmp .decX "bitloop", delay := 7 }
      , { stmt := .out .pindirs 1, delay := 7 }                               -- acknowledge bit
      , { stmt := .nop, side := some 1, delay := 5 }
      , { stmt := .wait true .gpio i2cFastScl, delay := 7 }
      , { stmt := .jmp .pin "do_nack", side := some 0, delay := 5 }
      , { label := some "entry_point", stmt := .out .x 6 }
      , { stmt := .out .y 1 }
      , { stmt := .jmp .notX "do_byte" }
      , { stmt := .out .null 32 }
      , { label := some "do_exec", stmt := .out .exec 16 }
      , { label := some "wrap_end", stmt := .jmp .decX "do_exec" } ] }

/-- The fast mode controller on GPIO 2 and 3. -/
def i2cFast (div : Nat) : Firmware := i2cFirmware i2cFastProgram i2cFastSda i2cFastScl div

/-- Four instructions from which the host builds START, STOP and repeated START. Each sets SCL
(side-set) and SDA (`set pindirs`) and holds them for eight cycles. They are sent through the FIFO
and executed, and never sit in the program memory. -/
def i2cTable : Program :=
  { name := "set_scl_sda", sidesetCount := 1, sidesetOpt := true, sidesetPindirs := true
    lines :=
      [ { stmt := .set .pindirs 0, side := some 0, delay := 7 }   -- SCL 0, SDA 0
      , { stmt := .set .pindirs 1, side := some 0, delay := 7 }   -- SCL 0, SDA 1
      , { stmt := .set .pindirs 0, side := some 1, delay := 7 }   -- SCL 1, SDA 0
      , { stmt := .set .pindirs 1, side := some 1, delay := 7 } ] } -- SCL 1, SDA 1

/-- The FIFO word for one byte of data: the 16-bit record in the top half. -/
def i2cData (data : BitVec 8) (final nak : Bool) : Word :=
  let hw : Nat := (if final then 512 else 0) + data.toNat * 2 + (if nak then 1 else 0)
  BitVec.ofNat 32 (hw <<< 16)

/-- The FIFO word that says "the next `n + 1` words are instructions". -/
def i2cInstrHeader (n : Nat) : Word := BitVec.ofNat 32 ((n % 64) <<< 26)

/-- An instruction as a FIFO word, in the top half. -/
def i2cInstrWord (w : BitVec 16) : Word := w.setWidth 32 <<< 16

/-! ## START, STOP and repeated START

What the host puts into the TX FIFO for them: a header, then entries of the table. -/

/-- The words of the table. Assembling it doesn't fail (`i2cTable_assembles`). -/
def i2cTableWords : List (BitVec 16) :=
  match assemble i2cTable with
  | .ok ws => ws
  | .error _ => []

/-- Entry `i` of the table as a FIFO word. -/
def i2cTbl (i : Nat) : Word := i2cInstrWord (i2cTableWords.getD i 0)

/-- A header and the given entries of the table as FIFO words. -/
def i2cInstrSeq (entries : List Nat) : List Word :=
  i2cInstrHeader (entries.length - 1) :: entries.map i2cTbl

/-- START: SDA goes low while SCL is high and stays so for `rep` entries of eight cycles, then SCL
goes low. -/
def i2cStartSeq (rep : Nat := 1) : List Word := i2cInstrSeq (List.replicate rep 2 ++ [0])

/-- STOP: with SDA low, SCL goes high for `rep` entries, then SDA goes high, and the bus rests for
`free` entries before the next record. -/
def i2cStopSeq (rep : Nat := 1) (free : Nat := 1) : List Word :=
  i2cInstrSeq ([0] ++ List.replicate rep 2 ++ List.replicate free 3)

/-- Repeated START: SDA goes high while SCL is low, SCL goes high for `rep` entries, SDA goes low
for `rep` entries, and SCL goes low. -/
def i2cRestartSeq (rep : Nat := 1) : List Word :=
  i2cInstrSeq ([1] ++ List.replicate rep 3 ++ List.replicate rep 2 ++ [0])

/-- The controller of the pico-examples assembles. -/
theorem i2c_assembles : (i2c 1).assembles = true := by decide
/-- The fast mode controller assembles. -/
theorem i2cFast_assembles : (i2cFast 1).assembles = true := by decide
/-- The START and STOP table assembles. -/
theorem i2cTable_assembles : (assemble i2cTable).toBool = true := by decide

/-- The I2C firmware that `corollary emit` writes. -/
def i2cAll : List (String × Firmware) :=
  [ ("i2c", i2c 1), ("i2c_fast", i2cFast 1),
    ("set_scl_sda", { program := i2cTable, config := (i2c 1).config, pins := [("sda", i2cSda), ("scl", i2cScl)] }) ]

end Corollary.Programs

namespace Corollary

/-! ## A device to talk to

A small I2C device for the scenarios and the theorems. It says ACK to every address and to every
byte that it is sent, remembers those bytes, and answers a read with the bytes of `readData`.
`test/test.py` has the same one in Python. -/

/-- An I2C device, with everything that it remembers between two clocks. -/
structure I2cSlave where
  /-- The pin that is SDA. -/
  sda : Nat
  /-- The pin that is SCL. -/
  scl : Nat
  /-- The bytes that it answers reads with. -/
  readData : List (BitVec 8)
  /-- SCL one clock ago, to see its edges. -/
  sclPrev : Bool := true
  /-- SDA one clock ago. -/
  sdaPrev : Bool := true
  /-- There was a START and no STOP yet. -/
  active : Bool := false
  /-- Bits of the current byte so far. -/
  bitCnt : Nat := 0
  /-- The bits of the current byte. -/
  shift : Nat := 0
  /-- How many bytes there were since START. Byte 0 is the address. -/
  byteIdx : Nat := 0
  /-- The controller is reading: the last bit of the address was 1. -/
  reading : Bool := false
  /-- The current clock of SCL is the one of the acknowledge bit. -/
  ackPhase : Bool := false
  /-- Which byte of `readData` is next. -/
  readIdx : Nat := 0
  /-- The device pulls SDA low in this clock. -/
  driveLow : Bool := false
  /-- The bytes that it has got, addresses too, the oldest first. Nothing depends on this. It's for
  the theorems to look at. -/
  received : List Nat := []
  deriving Repr

namespace I2cSlave

/-- The bit that the device sends as number `bit` of the current byte, the highest first. After the
last byte of `readData` it sends ones. -/
def readBit (m : I2cSlave) (bit : Nat) : Bool :=
  ((m.readData.getD m.readIdx 0xFF).getLsbD (7 - bit))

/-- One clock of the device: what it does after seeing these levels on the bus. -/
def step (m : I2cSlave) (sda scl : Bool) : I2cSlave :=
  let m' :=
    if scl ∧ m.sclPrev ∧ m.sdaPrev ∧ ¬sda then
      -- START or repeated START
      { m with active := true, bitCnt := 0, shift := 0, byteIdx := 0, reading := false,
               ackPhase := false, driveLow := false }
    else if scl ∧ m.sclPrev ∧ ¬m.sdaPrev ∧ sda then
      -- STOP
      { m with active := false, driveLow := false, ackPhase := false }
    else if ¬m.active then m
    else if scl ∧ ¬m.sclPrev then
      -- rising edge: sample
      if m.ackPhase then
        -- the controller acknowledges a read byte, and SDA high means NAK: stop supplying data
        if m.reading ∧ m.byteIdx > 0 ∧ sda then { m with reading := false } else m
      else if m.reading ∧ m.byteIdx > 0 then { m with bitCnt := m.bitCnt + 1 }
      else { m with shift := (m.shift * 2 + (if sda then 1 else 0)) % 256, bitCnt := m.bitCnt + 1 }
    else if ¬scl ∧ m.sclPrev then
      -- falling edge: change what we drive
      if m.ackPhase then
        let byteIdx := m.byteIdx + 1
        let readIdx := if m.reading ∧ m.byteIdx > 0 then m.readIdx + 1 else m.readIdx
        let m := { m with ackPhase := false, bitCnt := 0, shift := 0, byteIdx := byteIdx,
                          readIdx := readIdx }
        if m.reading then { m with driveLow := !m.readBit 0 } else { m with driveLow := false }
      else if m.bitCnt = 8 then
        let reading := if m.byteIdx = 0 then m.shift % 2 = 1 else m.reading
        let received := if m.reading ∧ m.byteIdx > 0 then m.received else m.received ++ [m.shift]
        let m := { m with ackPhase := true, reading := reading, received := received }
        -- acknowledge addresses and written bytes, and let go of the line while the controller
        -- acknowledges
        { m with driveLow := !(m.reading ∧ m.byteIdx > 0) }
      else if m.reading ∧ m.byteIdx > 0 then { m with driveLow := !m.readBit m.bitCnt }
      else m
    else m
  { m' with sclPrev := scl, sdaPrev := sda }

end I2cSlave

end Corollary
