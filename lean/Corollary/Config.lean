import Std.Tactic.BVDecide
import Corollary.ISA

/-!
# Settings and register addresses

Before a program can run, the host has to tell a state machine which pins to use, how fast to go and
which way to shift. It does that by writing 32-bit registers over SPI, the four-wire bus on the
chip's edge. This file has both sides of that: the settings as named fields, and where each field
sits in the 32-bit word that the host sends. The theorems say that packing the settings into a word
and unpacking them again loses nothing.

The register file in the Verilog has the same layouts, and the firmware images and scenarios that
Lean writes for the tests are made with the ones here.
-/

namespace Corollary

/-- How many state machines the chip has. The register map has room for four. The slots from `numSM`
on read back their defaults and ignore writes. -/
def numSM : Nat := 3
/-- How many instructions fit into the program memory, which all machines share. -/
def imemSize : Nat := 32
/-- How many words fit into each FIFO. Every machine has two of these queues, TX from the host and
RX to the host. -/
def fifoDepth : Nat := 4

/-- How the two shift registers of a machine behave: in which direction they shift, whether they
fill and empty themselves (autopull and autopush), and whether their bits also go through the CRC
unit. -/
structure ShiftCtrl where
  /-- The ISR goes to the RX FIFO by itself once it holds `pushThresh` bits. -/
  autopush : Bool := false
  /-- The OSR refills itself from the TX FIFO once `pullThresh` bits have left it. -/
  autopull : Bool := false
  /-- `true`: `in` shifts right, new bits enter at the top. -/
  inShiftRight : Bool := true
  /-- `true`: `out` shifts right, bits leave from the bottom. -/
  outShiftRight : Bool := true
  /-- Autopush threshold in bits. 0 means 32. -/
  pushThresh : BitVec 5 := 0
  /-- Autopull threshold in bits. 0 means 32. -/
  pullThresh : BitVec 5 := 0
  /-- Every `in` of one bit also feeds that bit to the CRC register. -/
  crcIn : Bool := false
  /-- Every `out` of one bit also feeds that bit to the CRC register. -/
  crcOut : Bool := false
  /-- `true`: the CRC register shifts right, least significant bit first, with the bits of the
  polynomial reversed to match; `false`: it shifts left, with the polynomial aligned to bit 31. -/
  crcRight : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Where a program wraps around, which pin `jmp pin` tests, how side-set works (pins that an
instruction writes on the side) and what the `status` source compares. -/
structure ExecCtrl where
  /-- Where the program goes on after `wrapTop`. This jump costs no cycle. -/
  wrapBottom : BitVec 5 := 0
  /-- The last instruction before the program wraps around. -/
  wrapTop : BitVec 5 := 31
  /-- The pin that `jmp pin` tests. -/
  jmpPin : BitVec 5 := 0
  /-- Side-set is optional: an instruction only writes the side-set pins if its bit 12 is set. -/
  sideEn : Bool := false
  /-- Side-set writes the directions of its pins and not their values. -/
  sidePindir : Bool := false
  /-- `false`: `status` is all ones while the TX FIFO holds fewer than `statusN` words; `true`: the
  same for the RX FIFO. -/
  statusSel : Bool := false
  /-- The level that `status` compares with. -/
  statusN : BitVec 3 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Which pins a machine's instructions mean. Each kind of instruction has its own group: a first
pin and how many follow it. -/
structure PinCtrl where
  /-- First pin of `out pins` and `mov pins`. -/
  outBase : BitVec 5 := 0
  /-- First pin of `set pins`. -/
  setBase : BitVec 5 := 0
  /-- First pin of the side-set. -/
  sidesetBase : BitVec 5 := 0
  /-- The pin that `in pins` reads as bit 0. -/
  inBase : BitVec 5 := 0
  /-- Pins written by `out pins` and `mov pins`, 0..32. -/
  outCount : BitVec 6 := 0
  /-- Pins written by `set pins`, 0..5. -/
  setCount : BitVec 3 := 5
  /-- Side-set bits, 0..5. -/
  sidesetCount : BitVec 3 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Everything that the host can set for one state machine. -/
structure SMConfig where
  /-- The machine runs in one of every `clkdiv` clocks of the chip. 0 means 1. -/
  clkdiv : BitVec 16 := 1
  exec : ExecCtrl := {}
  shift : ShiftCtrl := {}
  pins : PinCtrl := {}
  /-- The CRC polynomial without its leading term: with its bits reversed for a register that shifts
  right, aligned to bit 31 for one that shifts left (CRC-15 for CAN is `0x4599 <<< 17`). -/
  crcPoly : Word := 0
  deriving DecidableEq, Repr, Inhabited

/-- The divider as the hardware uses it: 0 counts as 1. -/
def SMConfig.div (c : SMConfig) : Nat := if c.clkdiv = 0 then 1 else c.clkdiv.toNat

/-- A threshold in bits. The field has five bits, so 32 is written as 0. -/
def thresh (t : BitVec 5) : Nat := if t = 0 then 32 else t.toNat

/-- The number of bits that an `in` or `out` shifts. Here too, 32 is written as 0. -/
def bitCount (n : BitVec 5) : Nat := if n = 0 then 32 else n.toNat

/-- Inverters at the edge of the chip, for signals that a protocol wants upside down. -/
structure GpioCfg where
  /-- Inverts the output enables of the eight pins that go both ways. Open-drain buses such as I2C
  need it: a pin pulls the line low or lets go of it, and never drives it high. -/
  oeInv : BitVec 8 := 0
  /-- Inverts what the chip drives on GPIO 0 to 14. -/
  outInv : BitVec 15 := 0
  /-- Inverts what programs read from the pads of GPIO 0 to 7 and 15 to 19, like the RP2040's input
  override. -/
  inInv : BitVec 20 := 0
  deriving DecidableEq, Repr, Inhabited

/-! ## How the settings are packed into words

`toWord` is what the host writes and `ofWord` is what the chip reads from it. -/

/-- The SMn_SHIFTCTRL register for these settings. -/
def ShiftCtrl.toWord (s : ShiftCtrl) : Word :=
  ((0 : BitVec 15) ++ BitVec.ofBool s.crcRight ++ BitVec.ofBool s.crcOut ++ BitVec.ofBool s.crcIn ++
    s.pullThresh ++ s.pushThresh ++ BitVec.ofBool s.outShiftRight ++
    BitVec.ofBool s.inShiftRight ++ BitVec.ofBool s.autopull ++ BitVec.ofBool s.autopush)

/-- The settings in an SMn_SHIFTCTRL register. -/
def ShiftCtrl.ofWord (w : Word) : ShiftCtrl :=
  { autopush := w.getLsbD 0
    autopull := w.getLsbD 1
    inShiftRight := w.getLsbD 2
    outShiftRight := w.getLsbD 3
    pushThresh := w.extractLsb' 4 5
    pullThresh := w.extractLsb' 9 5
    crcIn := w.getLsbD 14
    crcOut := w.getLsbD 15
    crcRight := w.getLsbD 16 }

/-- The SMn_EXECCTRL register for these settings. -/
def ExecCtrl.toWord (e : ExecCtrl) : Word :=
  ((0 : BitVec 11) ++ e.statusN ++ BitVec.ofBool e.statusSel ++ BitVec.ofBool e.sidePindir ++
    BitVec.ofBool e.sideEn ++ e.jmpPin ++ e.wrapTop ++ e.wrapBottom)

/-- The settings in an SMn_EXECCTRL register. -/
def ExecCtrl.ofWord (w : Word) : ExecCtrl :=
  { wrapBottom := w.extractLsb' 0 5
    wrapTop := w.extractLsb' 5 5
    jmpPin := w.extractLsb' 10 5
    sideEn := w.getLsbD 15
    sidePindir := w.getLsbD 16
    statusSel := w.getLsbD 17
    statusN := w.extractLsb' 18 3 }

/-- The SMn_PINCTRL register for these settings. -/
def PinCtrl.toWord (p : PinCtrl) : Word :=
  (p.sidesetCount ++ p.setCount ++ p.outCount ++ p.inBase ++ p.sidesetBase ++ p.setBase ++ p.outBase)

/-- The settings in an SMn_PINCTRL register. -/
def PinCtrl.ofWord (w : Word) : PinCtrl :=
  { outBase := w.extractLsb' 0 5
    setBase := w.extractLsb' 5 5
    sidesetBase := w.extractLsb' 10 5
    inBase := w.extractLsb' 15 5
    outCount := w.extractLsb' 20 6
    setCount := w.extractLsb' 26 3
    sidesetCount := w.extractLsb' 29 3 }

/-- The SMn_CLKDIV register for a divider. -/
def clkdivToWord (d : BitVec 16) : Word := (0 : BitVec 16) ++ d
/-- The divider in an SMn_CLKDIV register. -/
def clkdivOfWord (w : Word) : BitVec 16 := w.extractLsb' 0 16

/-! ### Nothing is lost

Settings that are packed into a word and unpacked again are the settings we started with. -/

/-- A one-bit vector made from a Boolean has that Boolean as its bit 0. -/
private theorem ofBool_getLsbD' (b : Bool) : (BitVec.ofBool b).getLsbD 0 = b := by
  cases b <;> rfl

/-- The shift settings survive the trip through their register. -/
theorem ShiftCtrl.ofWord_toWord (s : ShiftCtrl) : ShiftCtrl.ofWord s.toWord = s := by
  obtain ⟨a, b, c, d, pt, lt, ci, co, cr⟩ := s
  simp only [ShiftCtrl.ofWord, ShiftCtrl.toWord, ShiftCtrl.mk.injEq]
  cases a <;> cases b <;> cases c <;> cases d <;> cases ci <;> cases co <;> cases cr <;>
    simp only [BitVec.ofBool] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- The wrap, jump pin, side-set and status settings survive the trip through their register. -/
theorem ExecCtrl.ofWord_toWord (e : ExecCtrl) : ExecCtrl.ofWord e.toWord = e := by
  obtain ⟨wb, wt, jp, se, sp, ss, sn⟩ := e
  simp only [ExecCtrl.ofWord, ExecCtrl.toWord, ExecCtrl.mk.injEq]
  cases se <;> cases sp <;> cases ss <;> simp only [BitVec.ofBool] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- The pin groups survive the trip through their register. -/
theorem PinCtrl.ofWord_toWord (p : PinCtrl) : PinCtrl.ofWord p.toWord = p := by
  obtain ⟨ob, sb, ssb, ib, oc, sc, ssc⟩ := p
  simp only [PinCtrl.ofWord, PinCtrl.toWord, PinCtrl.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- The divider survives the trip through its register. -/
theorem clkdivOfWord_toWord (d : BitVec 16) : clkdivOfWord (clkdivToWord d) = d := by
  simp only [clkdivOfWord, clkdivToWord]; bv_decide

/-! ## The register map

The addresses have seven bits and travel in the first byte of each SPI transfer. Every register is
32 bits wide, and `docs/REGISTERS.md` has them field by field. -/
namespace Reg

/-- Turns the machines on and off, and restarts them or their clock dividers. -/
def ctrl : BitVec 7 := 0x00
/-- Which FIFOs are full and which are empty. -/
def fstat : BitVec 7 := 0x01
/-- Four flags for each machine that stay set until the host clears them: the machine had to wait
for an empty TX or a full RX FIFO, the host wrote to a full TX FIFO, or it read from an empty RX
FIFO. -/
def fdebug : BitVec 7 := 0x02
/-- How many words each FIFO holds. -/
def flevel : BitVec 7 := 0x03
/-- The interrupt flags. Writing a one clears the flag. -/
def irq : BitVec 7 := 0x04
/-- Writing a one here raises the interrupt flag. -/
def irqForce : BitVec 7 := 0x05
/-- The levels at the pads, as programs see them. -/
def gpioIn : BitVec 7 := 0x06
/-- The values that the machines drive. -/
def gpioOut : BitVec 7 := 0x07
/-- The directions of the pins that go both ways. -/
def gpioOe : BitVec 7 := 0x08
/-- `GpioCfg.oeInv`. -/
def gpioOeInv : BitVec 7 := 0x09
/-- `GpioCfg.outInv`. -/
def gpioOutInv : BitVec 7 := 0x0A
/-- `GpioCfg.inInv`. -/
def gpioInInv : BitVec 7 := 0x0D
/-- Reads as `idValue`, so that a host can tell that it is talking to this chip. -/
def id : BitVec 7 := 0x0B
/-- Reads as `versionValue`. -/
def version : BitVec 7 := 0x0C

/-- The TX FIFO of machine `i`: a write appends a word. -/
def txf (i : Nat) : BitVec 7 := 0x10 + BitVec.ofNat 7 i
/-- The RX FIFO of machine `i`: a read takes the oldest word out. -/
def rxf (i : Nat) : BitVec 7 := 0x14 + BitVec.ofNat 7 i

/-- The first of the eight registers of machine `i`. -/
def smBase (i : Nat) : BitVec 7 := 0x20 + BitVec.ofNat 7 (8 * i)
/-- The clock divider of machine `i`. -/
def smClkdiv (i : Nat) : BitVec 7 := smBase i + 0
/-- `ExecCtrl` of machine `i`, with "it is stalled" in bit 31. -/
def smExecCtrl (i : Nat) : BitVec 7 := smBase i + 1
/-- `ShiftCtrl` of machine `i`. -/
def smShiftCtrl (i : Nat) : BitVec 7 := smBase i + 2
/-- The program counter of machine `i`. A read also gives its two shift counts. -/
def smAddr (i : Nat) : BitVec 7 := smBase i + 3
/-- Writing an instruction here makes machine `i` execute it at once. A read gives the instruction
that is up next. -/
def smInstr (i : Nat) : BitVec 7 := smBase i + 4
/-- `PinCtrl` of machine `i`. -/
def smPinCtrl (i : Nat) : BitVec 7 := smBase i + 5
/-- The CRC polynomial of machine `i`. -/
def smCrcPoly (i : Nat) : BitVec 7 := smBase i + 6
/-- The CRC register of machine `i`. -/
def smCrc (i : Nat) : BitVec 7 := smBase i + 7

/-- What to write to SMn_INSTR to execute `op`, with no side-set and no delay. -/
def instrWord (op : Op) : Word := (encode { ds := 0, op }).setWidth 32

/-- Word `a` of the program memory, `a < 32`. -/
def imem (a : Nat) : BitVec 7 := 0x40 + BitVec.ofNat 7 a

/-- The ASCII letters `CORO`. -/
def idValue : Word := 0x434F524F
/-- Major 0, minor 3. Minor 2 added the CRC registers, and minor 3 the input inversion and the shift
counts in SMn_ADDR. -/
def versionValue : Word := 0x00000003

end Reg

/-! ## Which pin is which

Programs number the pins from 0 to 19 (GPIO numbers). This is where they are on the Tiny Tapeout
board:
* 0 to 7: `uio[0..7]`, both ways, with the direction set by the program.
* 8 to 14: `uo_out[1..7]`, outputs only. A program that reads one gets the value it drives.
* 15 to 19: `ui_in[3..7]`, inputs only.
* `ui_in[0..2]` and `uo_out[0]` belong to the host's SPI port (SCK, MOSI, CS_n, MISO).
-/
namespace Pins


/-- The pins that programs read from a pad, as a mask. -/
def padReadable : BitVec 32 := 0x000F80FF
/-- The pins that exist, as a mask. -/
def existing : BitVec 32 := 0x000FFFFF

end Pins

end Corollary
