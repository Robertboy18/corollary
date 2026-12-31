/-!
# Instruction encoding

Corollary is a small chip that speaks wire protocols (UART, I2C, SPI, CAN and so on) by running tiny
programs, much like the PIO block of the RP2040, the microcontroller on the Raspberry Pi Pico. This
file says what one instruction is: an operation that reads pins, writes pins, shifts bits or counts,
packed into 16 bits. The assembler writes these words, the model in `Corollary.SM` runs them, and
the proof about the Verilog reads them through the same `decode`.

```
 15 14 13 | 12 11 10 9 8 | 7 6 5 4 3 2 1 0
  opcode  |  delay/side  |     payload
```

Each of the 65,536 words is exactly one instruction, and each instruction is exactly one word. That
is a theorem: `encode_decode` and `decode_encode` in `Corollary.Proofs.Isa`, checked by Lean's
kernel (the small program that has the last word on every proof). To make it true we give each
reserved encoding a name of its own instead of lumping them together. A reserved encoding doesn't
always do nothing: a reserved IN source shifts in zeros, and the reserved MOV operation 11 is an
ordinary move (docs/ISA.md, "Word format").
-/

namespace Corollary

/-- A 32-bit word, the size of every data register and FIFO entry in the chip. -/
abbrev Word := BitVec 32

/-- A statement about all bit vectors of a fixed width can be decided by trying each of them. Core
Lean has this for `Fin`, the numbers below a bound, and this instance carries it over. -/
instance decidableForallBitVec {w : Nat} (P : BitVec w → Prop) [DecidablePred P] :
    Decidable (∀ b : BitVec w, P b) :=
  decidable_of_iff (∀ i : Fin (2 ^ w), P (BitVec.ofFin i))
    ⟨fun h b => by
        have := h b.toFin
        simpa using this,
     fun h i => h (BitVec.ofFin i)⟩

/-- Bits of a bit vector, least significant first. -/
def lsbBits {w : Nat} (v : BitVec w) : List Bool := (List.range w).map v.getLsbD

/-- Bits of a bit vector, most significant first. -/
def msbBits {w : Nat} (v : BitVec w) : List Bool :=
  (List.range w).map fun i => v.getLsbD (w - 1 - i)

/-! ## The fields of an instruction

Each field is a small enumeration, with `ofBits` and `toBits` between its names and its bits. -/

/-- When a `jmp` is taken: always, if X or Y is zero, if X or Y is not zero (the register counts
down by one either way), if X and Y differ, if the jump pin is high, or if the output shift register
still has bits to send. -/
inductive JmpCond where
  | always | notX | decX | notY | decY | xNeY | pin | notOsre
  deriving DecidableEq, Repr, Inhabited

/-- What a `wait` watches: a pin by its number, a pin counted from the machine's input base, or an
interrupt flag. The reserved encoding doesn't wait at all. -/
inductive WaitSrc where
  | gpio | pin | irq | reserved3
  deriving DecidableEq, Repr, Inhabited

/-- Where an `in` takes its bits from. The two reserved encodings read as zero. -/
inductive InSrc where
  | pins | x | y | null | reserved4 | reserved5 | isr | osr
  deriving DecidableEq, Repr, Inhabited

/-- Where an `out` sends its bits. Sent to `pc` they are a jump, and sent to `exec` they run as the
next instruction. -/
inductive OutDst where
  | pins | x | y | null | pindirs | pc | isr | exec
  deriving DecidableEq, Repr, Inhabited

/-- Where a `mov` writes. `crc` (encoding 3) is reserved on the RP2040. Here it is the machine's CRC
register, which keeps a running checksum. -/
inductive MovDst where
  | pins | x | y | crc | exec | pc | isr | osr
  deriving DecidableEq, Repr, Inhabited

/-- What a `mov` does to the value on its way: nothing, flip every bit, or reverse the order of the
bits. The reserved encoding does nothing. -/
inductive MovOp where
  | none | invert | reverse | reserved3
  deriving DecidableEq, Repr, Inhabited

/-- What a `mov` reads. `status` is all ones or all zeros, depending on how full a FIFO is. `crc`
(encoding 4) is reserved on the RP2040. Here it is the machine's CRC register. -/
inductive MovSrc where
  | pins | x | y | null | crc | status | isr | osr
  deriving DecidableEq, Repr, Inhabited

/-- Where a `set` writes its five bits of data. The reserved encodings write nowhere. -/
inductive SetDst where
  | pins | x | y | reserved3 | pindirs | reserved5 | reserved6 | reserved7
  deriving DecidableEq, Repr, Inhabited

/-- The jump condition that three bits stand for. -/
def JmpCond.ofBits (b : BitVec 3) : JmpCond :=
  match b.toNat with
  | 0 => .always | 1 => .notX | 2 => .decX | 3 => .notY
  | 4 => .decY | 5 => .xNeY | 6 => .pin | _ => .notOsre

/-- The three bits of a jump condition. -/
def JmpCond.toBits : JmpCond → BitVec 3
  | .always => 0 | .notX => 1 | .decX => 2 | .notY => 3
  | .decY => 4 | .xNeY => 5 | .pin => 6 | .notOsre => 7

/-- The `wait` source that two bits stand for. -/
def WaitSrc.ofBits (b : BitVec 2) : WaitSrc :=
  match b.toNat with
  | 0 => .gpio | 1 => .pin | 2 => .irq | _ => .reserved3

/-- The two bits of a `wait` source. -/
def WaitSrc.toBits : WaitSrc → BitVec 2
  | .gpio => 0 | .pin => 1 | .irq => 2 | .reserved3 => 3

/-- The `in` source that three bits stand for. -/
def InSrc.ofBits (b : BitVec 3) : InSrc :=
  match b.toNat with
  | 0 => .pins | 1 => .x | 2 => .y | 3 => .null
  | 4 => .reserved4 | 5 => .reserved5 | 6 => .isr | _ => .osr

/-- The three bits of an `in` source. -/
def InSrc.toBits : InSrc → BitVec 3
  | .pins => 0 | .x => 1 | .y => 2 | .null => 3
  | .reserved4 => 4 | .reserved5 => 5 | .isr => 6 | .osr => 7

/-- The `out` destination that three bits stand for. -/
def OutDst.ofBits (b : BitVec 3) : OutDst :=
  match b.toNat with
  | 0 => .pins | 1 => .x | 2 => .y | 3 => .null
  | 4 => .pindirs | 5 => .pc | 6 => .isr | _ => .exec

/-- The three bits of an `out` destination. -/
def OutDst.toBits : OutDst → BitVec 3
  | .pins => 0 | .x => 1 | .y => 2 | .null => 3
  | .pindirs => 4 | .pc => 5 | .isr => 6 | .exec => 7

/-- The `mov` destination that three bits stand for. -/
def MovDst.ofBits (b : BitVec 3) : MovDst :=
  match b.toNat with
  | 0 => .pins | 1 => .x | 2 => .y | 3 => .crc
  | 4 => .exec | 5 => .pc | 6 => .isr | _ => .osr

/-- The three bits of a `mov` destination. -/
def MovDst.toBits : MovDst → BitVec 3
  | .pins => 0 | .x => 1 | .y => 2 | .crc => 3
  | .exec => 4 | .pc => 5 | .isr => 6 | .osr => 7

/-- The `mov` operation that two bits stand for. -/
def MovOp.ofBits (b : BitVec 2) : MovOp :=
  match b.toNat with
  | 0 => .none | 1 => .invert | 2 => .reverse | _ => .reserved3

/-- The two bits of a `mov` operation. -/
def MovOp.toBits : MovOp → BitVec 2
  | .none => 0 | .invert => 1 | .reverse => 2 | .reserved3 => 3

/-- The `mov` source that three bits stand for. -/
def MovSrc.ofBits (b : BitVec 3) : MovSrc :=
  match b.toNat with
  | 0 => .pins | 1 => .x | 2 => .y | 3 => .null
  | 4 => .crc | 5 => .status | 6 => .isr | _ => .osr

/-- The three bits of a `mov` source. -/
def MovSrc.toBits : MovSrc → BitVec 3
  | .pins => 0 | .x => 1 | .y => 2 | .null => 3
  | .crc => 4 | .status => 5 | .isr => 6 | .osr => 7

/-- The `set` destination that three bits stand for. -/
def SetDst.ofBits (b : BitVec 3) : SetDst :=
  match b.toNat with
  | 0 => .pins | 1 => .x | 2 => .y | 3 => .reserved3
  | 4 => .pindirs | 5 => .reserved5 | 6 => .reserved6 | _ => .reserved7

/-- The three bits of a `set` destination. -/
def SetDst.toBits : SetDst → BitVec 3
  | .pins => 0 | .x => 1 | .y => 2 | .reserved3 => 3
  | .pindirs => 4 | .reserved5 => 5 | .reserved6 => 6 | .reserved7 => 7

/-! ### There and back

For each field: a name survives being encoded and decoded, and so do the bits the other way around.
The theorems about whole instructions in `Corollary.Proofs.Isa` rest on these. -/

/-- A jump condition survives encoding and decoding. -/
theorem JmpCond.ofBits_toBits (c : JmpCond) : JmpCond.ofBits c.toBits = c := by
  cases c <;> rfl
/-- Any three bits survive being read as a jump condition. -/
theorem JmpCond.toBits_ofBits : ∀ b : BitVec 3, (JmpCond.ofBits b).toBits = b := by decide

/-- A `wait` source survives encoding and decoding. -/
theorem WaitSrc.ofBits_toBits (c : WaitSrc) : WaitSrc.ofBits c.toBits = c := by
  cases c <;> rfl
/-- Any two bits survive being read as a `wait` source. -/
theorem WaitSrc.toBits_ofBits : ∀ b : BitVec 2, (WaitSrc.ofBits b).toBits = b := by decide

/-- An `in` source survives encoding and decoding. -/
theorem InSrc.ofBits_toBits (c : InSrc) : InSrc.ofBits c.toBits = c := by
  cases c <;> rfl
/-- Any three bits survive being read as an `in` source. -/
theorem InSrc.toBits_ofBits : ∀ b : BitVec 3, (InSrc.ofBits b).toBits = b := by decide

/-- An `out` destination survives encoding and decoding. -/
theorem OutDst.ofBits_toBits (c : OutDst) : OutDst.ofBits c.toBits = c := by
  cases c <;> rfl
/-- Any three bits survive being read as an `out` destination. -/
theorem OutDst.toBits_ofBits : ∀ b : BitVec 3, (OutDst.ofBits b).toBits = b := by decide

/-- A `mov` destination survives encoding and decoding. -/
theorem MovDst.ofBits_toBits (c : MovDst) : MovDst.ofBits c.toBits = c := by
  cases c <;> rfl
/-- Any three bits survive being read as a `mov` destination. -/
theorem MovDst.toBits_ofBits : ∀ b : BitVec 3, (MovDst.ofBits b).toBits = b := by decide

/-- A `mov` operation survives encoding and decoding. -/
theorem MovOp.ofBits_toBits (c : MovOp) : MovOp.ofBits c.toBits = c := by
  cases c <;> rfl
/-- Any two bits survive being read as a `mov` operation. -/
theorem MovOp.toBits_ofBits : ∀ b : BitVec 2, (MovOp.ofBits b).toBits = b := by decide

/-- A `mov` source survives encoding and decoding. -/
theorem MovSrc.ofBits_toBits (c : MovSrc) : MovSrc.ofBits c.toBits = c := by
  cases c <;> rfl
/-- Any three bits survive being read as a `mov` source. -/
theorem MovSrc.toBits_ofBits : ∀ b : BitVec 3, (MovSrc.ofBits b).toBits = b := by decide

/-- A `set` destination survives encoding and decoding. -/
theorem SetDst.ofBits_toBits (c : SetDst) : SetDst.ofBits c.toBits = c := by
  cases c <;> rfl
/-- Any three bits survive being read as a `set` destination. -/
theorem SetDst.toBits_ofBits : ∀ b : BitVec 3, (SetDst.ofBits b).toBits = b := by decide

/-! ## Instructions -/

/-- What an instruction does: everything in it except the delay/side-set field. -/
inductive Op where
  /-- `jmp cond addr`: go on at `addr` if the condition holds -/
  | jmp (cond : JmpCond) (addr : BitVec 5)
  /-- `wait pol src idx`: stay here until the pin or flag has the level `pol` -/
  | wait (pol : Bool) (src : WaitSrc) (idx : BitVec 5)
  /-- `in src count`: shift bits into the input shift register (ISR). A count of 0 means 32 -/
  | in_ (src : InSrc) (count : BitVec 5)
  /-- `out dst count`: shift bits out of the output shift register (OSR). A count of 0 means 32 -/
  | out (dst : OutDst) (count : BitVec 5)
  /-- `push [iffull] [block]`: put the ISR into the RX FIFO, the queue to the host. `low` holds the
  five reserved low bits -/
  | push (ifFull block : Bool) (low : BitVec 5)
  /-- `pull [ifempty] [block]`: fill the OSR from the TX FIFO, the queue from the host. `low` holds
  the five reserved low bits -/
  | pull (ifEmpty block : Bool) (low : BitVec 5)
  /-- `mov dst (op src)`: copy a register or the pins, inverted or bit-reversed if asked -/
  | mov (dst : MovDst) (op : MovOp) (src : MovSrc)
  /-- `irq [clear] [wait] idx`: raise or clear a flag that the other machines and the host can see.
  `high` is the reserved bit 7 -/
  | irq (high clear wait : Bool) (idx : BitVec 5)
  /-- `set dst data`: write five bits -/
  | set (dst : SetDst) (data : BitVec 5)
  deriving DecidableEq, Repr, Inhabited

/-- A whole instruction: the operation and the five bits of the delay/side-set field. How those five
bits split into a delay and pin values depends on the machine's configuration and not on the
instruction, so `ds` stays raw here. -/
structure Instr where
  ds : BitVec 5
  op : Op
  deriving DecidableEq, Repr, Inhabited

/-- The operation in a word: `decode` without the delay/side-set field. -/
def decodeOp (w : BitVec 16) : Op :=
  let opc := w.extractLsb' 13 3
  let f75 := w.extractLsb' 5 3
  let f40 := w.extractLsb' 0 5
  if opc = 0 then .jmp (JmpCond.ofBits f75) f40
  else if opc = 1 then .wait (w.getLsbD 7) (WaitSrc.ofBits (w.extractLsb' 5 2)) f40
  else if opc = 2 then .in_ (InSrc.ofBits f75) f40
  else if opc = 3 then .out (OutDst.ofBits f75) f40
  else if opc = 4 then
    (if w.getLsbD 7 then .pull (w.getLsbD 6) (w.getLsbD 5) f40
     else .push (w.getLsbD 6) (w.getLsbD 5) f40)
  else if opc = 5 then
    .mov (MovDst.ofBits f75) (MovOp.ofBits (w.extractLsb' 3 2)) (MovSrc.ofBits (w.extractLsb' 0 3))
  else if opc = 6 then .irq (w.getLsbD 7) (w.getLsbD 6) (w.getLsbD 5) f40
  else .set (SetDst.ofBits f75) f40

/-- The instruction in a word. Every word has one, so there is no error case. -/
def decode (w : BitVec 16) : Instr :=
  { ds := w.extractLsb' 8 5, op := decodeOp w }

/-- The opcode of an operation, bits 15 to 13. `push` and `pull` share one. -/
def Op.opcode : Op → BitVec 3
  | .jmp .. => 0 | .wait .. => 1 | .in_ .. => 2 | .out .. => 3
  | .push .. => 4 | .pull .. => 4 | .mov .. => 5 | .irq .. => 6 | .set .. => 7

/-- The payload of an operation, bits 7 to 0. -/
def Op.payload : Op → BitVec 8
  | .jmp c a => (c.toBits.setWidth 8 <<< 5) ||| a.setWidth 8
  | .wait pol src idx =>
      ((BitVec.ofBool pol).setWidth 8 <<< 7) ||| (src.toBits.setWidth 8 <<< 5) ||| idx.setWidth 8
  | .in_ s n => (s.toBits.setWidth 8 <<< 5) ||| n.setWidth 8
  | .out d n => (d.toBits.setWidth 8 <<< 5) ||| n.setWidth 8
  | .push f b low =>
      ((BitVec.ofBool f).setWidth 8 <<< 6) ||| ((BitVec.ofBool b).setWidth 8 <<< 5) ||| low.setWidth 8
  | .pull e b low =>
      (0x80 : BitVec 8) ||| ((BitVec.ofBool e).setWidth 8 <<< 6) |||
        ((BitVec.ofBool b).setWidth 8 <<< 5) ||| low.setWidth 8
  | .mov d o s => (d.toBits.setWidth 8 <<< 5) ||| (o.toBits.setWidth 8 <<< 3) ||| s.toBits.setWidth 8
  | .irq h c w idx =>
      ((BitVec.ofBool h).setWidth 8 <<< 7) ||| ((BitVec.ofBool c).setWidth 8 <<< 6) |||
        ((BitVec.ofBool w).setWidth 8 <<< 5) ||| idx.setWidth 8
  | .set d data => (d.toBits.setWidth 8 <<< 5) ||| data.setWidth 8

/-- The word of an instruction, the other direction of `decode`. -/
def encode (i : Instr) : BitVec 16 :=
  (i.op.opcode.setWidth 16 <<< 13) ||| (i.ds.setWidth 16 <<< 8) ||| i.op.payload.setWidth 16

end Corollary
