import Corollary.Programs

/-!
# Sending CAN frames

CAN is the bus in cars: many nodes on one pair of wires, none of them in charge. A 0 always wins
over a 1 on the wire (they are called dominant and recessive), and a frame that at least one node
has received correctly is acknowledged in a bit of its own, the ACK slot, while the sender is still
sending. This is a transmitter for data frames with an 11-bit identifier (CAN 2.0A). It drives the
TXD input of a transceiver chip on CAN_TX (GPIO 13, `uo_out[6]`) and reads its RXD on CAN_RX (GPIO
18, `ui_in[6]`).

The work is split as in other CAN transmitters for PIO. The host builds the frame: the checksum
(CRC-15), the extra bits that break up long runs (bit stuffing) and the order of the fields. That is
`canWords` below, which turns an identifier and a payload into words. The machine does everything
that needs exact timing. It sends the bits at the right rate, keeps the ACK slot recessive, looks at
CAN_RX four fifths of the way into that slot and pushes what it saw: 0 means that some node has
acknowledged the frame, 1 means no acknowledgment. It never looks at what is in the frame.

At 25 MHz a bit of 1 Mbit/s is 25 core clocks: divider 5 and five execution cycles per bit.

For each frame the TX FIFO gets a header and then the bits, the first one at the top of its word,
filled up with recessive bits to whole words.

```
header : [31:16] bits before the ACK slot, minus one   (start of frame through the CRC delimiter)
         [15:0]  bits after the ACK slot, minus one    (ACK delimiter, end of frame, pause, filling)
```

The filling just makes the pause between two frames longer, and it leaves the output shift register
empty for the next header. The frame has `canFrame` bits, and `canWords` computes both counts.
-/

namespace Corollary.Programs

open Corollary.Asm

/-- CAN_TX, to the transceiver's TXD: `uo_out[6]`. -/
def canTxPin : Nat := 13
/-- CAN_RX, from the transceiver's RXD: `ui_in[6]`. -/
def canRxPin : Nat := 18
/-- The machine that the transmitter runs on in the scenarios and proofs. -/
def canTxSm : Nat := 0
/-- The divider for 1 Mbit/s from a core clock of 25 MHz. -/
def canDiv : Nat := 5
/-- Core clocks per bit at the divider `canDiv`. -/
def canBitCycles : Nat := 25
/-- The clock within a bit at which our node model looks at the bus. It is a little before the
middle, so the transmitter's own look at four fifths comes later. -/
def canSamplePoint : Nat := 12

/-- Five execution cycles per bit: `out pins` with three cycles of delay, then the jump of the loop.
The ACK slot is one more `out` (the host has put a recessive bit there), followed by the sample. -/
def canTxProgram : Program :=
  { name := "can_tx"
    lines :=
      [ { stmt := .out .x 16 }
      , { stmt := .out .y 16 }
      , { label := some "prebits", stmt := .out .pins 1, delay := 3 }
      , { stmt := .jmp .decX "prebits" }
      , { stmt := .out .pins 1, delay := 3 }
      , { stmt := .in_ .pins 1 }
      , { label := some "postbits", stmt := .out .pins 1, delay := 3 }
      , { stmt := .jmp .decY "postbits" } ] }

/-- The machine's settings, without the wrap addresses, which `canTx` fills in from the program. The
OSR shifts left (highest bit first) and refills every 32 bits. The ISR pushes after a single bit, so
each ACK sample is a word of its own in the RX FIFO. -/
def canTxConfig (div : Nat) : SMConfig :=
  { clkdiv := BitVec.ofNat 16 div
    shift := { outShiftRight := false, inShiftRight := false
               autopull := true, autopush := true
               pullThresh := 0, pushThresh := 1 }
    pins := { outBase := BitVec.ofNat 5 canTxPin, outCount := 1
              setBase := BitVec.ofNat 5 canTxPin, setCount := 1
              inBase := BitVec.ofNat 5 canRxPin } }

/-- TXD is recessive before the machine starts. The pin is an output anyway, so its direction
changes nothing. -/
def canTxInit : List Op := [ .set .pins 1, .set .pindirs 1 ]

/-- The names of the pins. -/
def canTxPins : List (String × Nat) := [("tx", canTxPin), ("rx", canRxPin)]

/-- The program assembles. -/
theorem canTxProgram_assembles : (assemble canTxProgram).toBool = true := by decide

/-! ## Building a frame, the host's part -/

/-- The number that a list of bits stands for, the highest bit first. -/
def bitsToNat (bits : List Bool) : Nat :=
  bits.foldl (fun n b => 2 * n + (if b then 1 else 0)) 0

/-- The polynomial of CAN's checksum: x^15 + x^14 + x^10 + x^8 + x^7 + x^4 + x^3 + 1. -/
def canCrcPoly : BitVec 15 := 0x4599

/-- One step of the checksum as the CAN specification describes it: shift, and if the new bit
differs from the one that falls out, add the polynomial. -/
def crc15Step (crc : BitVec 15) (b : Bool) : BitVec 15 :=
  let shifted := crc <<< 1
  if b != crc.msb then shifted ^^^ canCrcPoly else shifted

/-- The CRC-15 of a list of bits: it starts at 0, and nothing is reversed or inverted. -/
def crc15 (bits : List Bool) : BitVec 15 := bits.foldl crc15Step 0

/-- Bit stuffing: after five equal bits in a row comes an extra one of the other kind, so that
receivers always have edges to follow. The extra bit counts as the first of the next run, and a run
of five at the very end gets one too. -/
def stuffBits (bits : List Bool) : List Bool :=
  go bits 0 false []
where
  go : List Bool → Nat → Bool → List Bool → List Bool
    | [], run, last, acc => (if run = 5 then (!last) :: acc else acc).reverse
    | b :: rest, run, last, acc =>
        if run = 5 then
          let s := !last
          go rest (if b = s then 2 else 1) b (b :: s :: acc)
        else
          go rest (if run = 0 then 1 else if b = last then run + 1 else 1) b (b :: acc)

/-- The frame up to the data, before stuffing: start of frame, identifier, three fixed bits (RTR,
IDE and r0), the number of bytes, and the bytes. There may be at most eight. -/
def canBody (id : BitVec 11) (data : List (BitVec 8)) : List Bool :=
  [false] ++ msbBits id ++ [false, false, false] ++ msbBits (BitVec.ofNat 4 data.length) ++
    data.flatMap msbBits

/-- The part of the frame that is stuffed: the body and its checksum. -/
def canStuffed (id : BitVec 11) (data : List (BitVec 8)) : List Bool :=
  let body := canBody id data
  stuffBits (body ++ msbBits (crc15 body))

/-- The whole frame as the transmitter sends it: the stuffed part, the CRC delimiter, the ACK slot
(recessive, since the acknowledgement has to come from someone else), the ACK delimiter, seven bits
for the end of the frame and three for the pause after it. -/
def canFrame (id : BitVec 11) (data : List (BitVec 8)) : List Bool :=
  canStuffed id data ++ [true, true, true] ++ List.replicate 7 true ++ List.replicate 3 true

/-- The header: how many bits come before and after the ACK slot, each minus one. -/
def canHeader (pre post : Nat) : Word :=
  BitVec.ofNat 32 (((pre - 1) % 65536) * 65536 + (post - 1) % 65536)

/-- Bits packed into words, the first bit at the top. The last word is filled up with recessive
bits. -/
def packWords (bits : List Bool) : List Word :=
  (List.range ((bits.length + 31) / 32)).map fun i =>
    let chunk := (bits.drop (32 * i)).take 32
    BitVec.ofNat 32 (bitsToNat (chunk ++ List.replicate (32 - chunk.length) true))

/-- What the host puts into the TX FIFO for one frame. -/
def canWords (id : BitVec 11) (data : List (BitVec 8)) : List Word :=
  let frame := canFrame id data
  let pre := (canStuffed id data).length + 1
  let total := ((frame.length + 31) / 32) * 32
  canHeader pre (total - pre - 1) :: packWords frame

/-! ## Reading a frame, for the theorems

A receiver that gets one sample per bit, starting with the start of the frame. It takes the stuffing
out, picks the fields apart, checks the CRC and the bits that have to have a fixed value, and
returns the identifier and the payload. The theorems hand it the levels that the chip drives on
CAN_TX. -/

/-- Takes `n` bits of data from the front of the stream and leaves out the stuffed ones. Before
them, there were `run` equal bits that ended in `last`. A stuffed bit that is due right after the
`n` bits is taken too. The result has the data, the rest of the stream and the run it ended with, or
`none` if the stream is too short. -/
def destuffN : List Bool → Nat → Nat → Bool → List Bool →
    Option (List Bool × List Bool × Nat × Bool)
  | rest, 0, run, last, acc =>
      if run = 5 then
        match rest with
        | s :: rest' => some (acc.reverse, rest', 1, s)
        | [] => none
      else some (acc.reverse, rest, run, last)
  | [], _ + 1, _, _, _ => none
  | b :: rest, n + 1, run, last, acc =>
      if run = 5 then destuffN rest (n + 1) 1 b acc
      else destuffN rest n (if run = 0 then 1 else if b = last then run + 1 else 1) b (b :: acc)

/-- The bytes in a list of bits, the highest bit first. -/
def bytesOf (bits : List Bool) : List (BitVec 8) :=
  (List.range (bits.length / 8)).map fun i => BitVec.ofNat 8 (bitsToNat ((bits.drop (8 * i)).take 8))

/-- Decodes a data frame from one sample per bit. `none` means that something in it is wrong. -/
def canReceive (bits : List Bool) : Option (BitVec 11 × List (BitVec 8)) := do
  -- SOF, identifier, RTR, IDE, r0, DLC: nineteen bits
  let (head, rest, run, last) ← destuffN bits 19 0 false []
  -- SOF dominant, RTR dominant (data frame), IDE dominant (standard identifier)
  guard (head.getD 0 true = false ∧ head.getD 12 true = false ∧ head.getD 13 true = false)
  let id := BitVec.ofNat 11 (bitsToNat ((head.drop 1).take 11))
  let len := min (bitsToNat ((head.drop 15).take 4)) 8
  let (body, rest, _, _) ← destuffN rest (8 * len + 15) run last []
  let data := body.take (8 * len)
  guard (crc15 (head ++ data) = BitVec.ofNat 15 (bitsToNat (body.drop (8 * len))))
  -- CRC delimiter recessive, the ACK slot at either level, ACK delimiter and EOF recessive
  guard (rest.getD 0 false = true ∧ (rest.drop 2).take 8 = List.replicate 8 true)
  return (id, bytesOf data)

/-- Our CRC-15 agrees with the catalogue of CRCs, which gives 0x059E for the text "123456789". -/
theorem crc15_check_vector :
    crc15 (([0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39] : List (BitVec 8)).flatMap msbBits)
      = 0x059E := by
  decide +kernel

/-- The transmitter with a bit of `5 * div` clocks: the host builds the frame, the machine sends it
and looks at the ACK slot. -/
def canTx (div : Nat) : Firmware :=
  { program := canTxProgram, config := withWrap canTxProgram (canTxConfig div)
    init := canTxInit, pins := canTxPins }

/-- The CAN firmware that `corollary emit` writes. -/
def canAll : List (String × Firmware) := [("can_tx", canTx canDiv)]

end Corollary.Programs

namespace Corollary

/-! ## Someone who acknowledges

A second CAN node, on the far side of the transceiver, for the scenarios. It samples each bit once,
takes out the stuffing to find the ACK slot, and pulls the bus dominant for that one bit. It only
takes a falling edge for a new frame if the bus was recessive for seven bits before. Without that
rule it would mistake the pin's level at reset for a frame. `CanNode` in `test/test.py` is the same,
line for line. -/

/-- A CAN node that acknowledges every frame, with everything that it remembers between two clocks. -/
structure CanNode where
  /-- The pin that it listens to. -/
  tx : Nat
  /-- The pin on which the chip sees the bus. -/
  rx : Nat
  /-- Clocks per bit. -/
  bitCycles : Nat
  /-- The clock within a bit at which it looks at the bus. -/
  samplePoint : Nat
  /-- The bus one clock ago, to see its edges. -/
  busPrev : Bool := true
  /-- How many clocks in a row the bus has been recessive, outside a frame. -/
  idle : Nat := 0
  /-- The node is following a frame. -/
  active : Bool := false
  /-- Clocks since the current bit began. -/
  phase : Nat := 0
  /-- Bits of this frame so far, without the stuffed ones. -/
  destuffed : Nat := 0
  /-- How many equal bits in a row there were last. It's 0 before the first bit. -/
  run : Nat := 0
  /-- The last bit. -/
  lastBit : Bool := false
  /-- How many bytes the frame has. -/
  dlc : Nat := 0
  /-- The node has seen the CRC delimiter, so the next bit is the ACK slot. -/
  delimSeen : Bool := false
  /-- The node pulls the bus dominant in this clock. -/
  driveLow : Bool := false
  /-- Frames acknowledged so far. Nothing depends on this. It's for the theorems to look at. -/
  acks : Nat := 0
  deriving Repr

namespace CanNode

/-- One clock of the node. `bus` is the level before the node's own new drive, and the result says
whether it drives in this clock. -/
def step (m : CanNode) (bus : Bool) : CanNode :=
  let m' :=
    if ¬m.active then
      let idle := if bus then m.idle + 1 else 0
      if m.busPrev ∧ ¬bus ∧ m.idle ≥ 7 * m.bitCycles then
        -- the start of a frame: bit 0 begins in this clock
        { m with idle, active := true, phase := 0, destuffed := 0, run := 0, lastBit := false,
                 dlc := 0, delimSeen := false, driveLow := false }
      else { m with idle }
    else
      let phase := m.phase + 1
      if phase = m.bitCycles then
        -- a new bit begins: the ACK slot comes after the CRC delimiter and is one bit long
        if m.driveLow then { m with phase := 0, driveLow := false, active := false, acks := m.acks + 1 }
        else if m.delimSeen then { m with phase := 0, driveLow := true }
        else { m with phase := 0 }
      else if phase = m.samplePoint then
        let endCrc := 34 + 8 * min m.dlc 8
        if m.destuffed < endCrc then
          if m.run = 5 then { m with phase, run := 1, lastBit := bus }
          else
            let dlc := if 15 ≤ m.destuffed ∧ m.destuffed < 19 then 2 * m.dlc + (if bus then 1 else 0) else m.dlc
            let run := if m.run = 0 then 1 else if bus = m.lastBit then m.run + 1 else 1
            { m with phase, destuffed := m.destuffed + 1, run, lastBit := bus, dlc }
        else if m.run = 5 then { m with phase, run := 0 }
        else { m with phase, delimSeen := true }
      else { m with phase }
  { m' with busPrev := bus }

end CanNode

end Corollary
