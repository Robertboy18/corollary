import Corollary.Asm
import Corollary.Config

/-!
# Packaging firmware

A program alone doesn't run. It also needs its machine's settings, a few instructions that the host
executes before it starts (to set up the pins, mostly), a place in memory and an address to start
at. A `Firmware` holds all of that. `Corollary.Scenario` turns one into the register writes that
load it, and `corollary emit` writes it to `firmware/` as JSON, a listing and a hex file.

The programs themselves are in `Corollary.Programs.*`, one file per protocol.
-/

namespace Corollary.Programs

open Corollary.Asm

/-- A program with everything that it needs to run on one state machine. -/
structure Firmware where
  /-- The program, before assembly. -/
  program : Program
  /-- The machine's settings. -/
  config : SMConfig
  /-- Instructions that the host executes through SMn_INSTR before it turns the machine on. -/
  init : List Op := []
  /-- Pin groups to use for `init` only. The ones in `config` come back before the machine starts. -/
  initPins : Option PinCtrl := none
  /-- Pins among GPIO 0 to 7 whose output enable is inverted, for open-drain buses. -/
  oeInv : BitVec 8 := 0
  /-- Pins among GPIO 0 to 14 whose value is inverted at the pad (SCK for SPI with CPOL 1). -/
  outInv : BitVec 15 := 0
  /-- Pads among GPIO 0 to 7 and 15 to 19 that programs read inverted, for programs that were
  written for the RP2040's input override. -/
  inInv : BitVec 20 := 0
  /-- The address of the program's first word. `Firmware.at` changes it. -/
  origin : Nat := 0
  /-- The label where the machine starts, or the wrap target if there is none. -/
  entry : Option String := none
  /-- Names for the pins, for the documentation and the tests. -/
  pins : List (String × Nat) := []

/-- A word of a program that is loaded `origin` places further up. The target of a `jmp` moves along
and every other word stays the same, which is what the RP2040's SDK does when it loads a PIO
program. It's enough as long as all jumps are `jmp` instructions. `Op.pcFromData` finds the programs
where it isn't. -/
def relocate (origin : Nat) (w : BitVec 16) : BitVec 16 :=
  match decode w with
  | { ds, op := .jmp c a } => encode { ds, op := .jmp c (a + BitVec.ofNat 5 origin) }
  | _ => w

/-- The assembled words, moved to the origin. If assembly fails there are none, but it doesn't fail
for the programs here (each file proves that at its end). -/
def Firmware.words (f : Firmware) : List (BitVec 16) :=
  match assemble f.program with
  | .ok ws => if f.origin = 0 then ws else ws.map (relocate f.origin)
  | .error _ => []

/-- This instruction loads the program counter with a number from a register or a FIFO (`out pc`,
`mov pc`). That is an absolute address, so `relocate` can't move it. -/
def _root_.Corollary.Op.pcFromData : Op → Bool
  | .out .pc _ => true
  | .mov .pc _ _ => true
  | _ => false

/-- The program runs at any address: no instruction in it takes a jump target from data. We compute
this from the assembled words, so nobody has to remember to set a flag. USB transmit is the one that
fails it, because its 2-bit codes are jump targets. It only runs at the address it was built for.

An instruction that arrives as data, through `out exec` or `mov exec`, isn't checked. A `jmp` among
those keeps its absolute address, so that data has to be built for the right place. The I2C table
only sends `set` that way. -/
def Firmware.relocatable (f : Firmware) : Bool :=
  f.words.all fun w => !(decode w).op.pcFromData

/-- The same firmware `n` words further up, so that another program fits below it: its jumps and its
wrap move along. This only makes sense if it is `relocatable`. -/
def Firmware.at (f : Firmware) (n : Nat) : Firmware :=
  let e := f.config.exec
  { f with origin := f.origin + n
           config := { f.config with exec := { e with wrapBottom := e.wrapBottom + BitVec.ofNat 5 n
                                                      wrapTop := e.wrapTop + BitVec.ofNat 5 n } } }

/-- The address that the host starts the machine at. -/
def Firmware.entryAddr (f : Firmware) : Nat :=
  match f.entry.bind (labelAddr f.program) with
  | some a => (f.origin + a) % 32
  | none => f.config.exec.wrapBottom.toNat

/-- The program assembles without an error. -/
def Firmware.assembles (f : Firmware) : Bool :=
  match assemble f.program with
  | .ok _ => true
  | .error _ => false

/-- The settings `c` with the wrap addresses that the program's labels say. -/
def withWrap (p : Program) (c : SMConfig) : SMConfig :=
  let (bottom, top) := wrapBounds p
  { c with exec := { c.exec with wrapBottom := BitVec.ofNat 5 bottom, wrapTop := BitVec.ofNat 5 top } }

end Corollary.Programs
