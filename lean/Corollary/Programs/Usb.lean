import Corollary.Programs

/-!
# Low-speed USB programs

Low speed USB is what keyboards and mice speak: 1.5 Mbit/s on two wires, D+ and D-, which almost
always have opposite levels. There is no clock wire, so the receiver has to follow the edges.

Three machines do it here, with three programs of Pico-PIO-USB, word for word. The receiver takes
the part that can't wait onto the chip: it finds the start of a packet, sets its bit clock again at
every change from K to J, turns levels into bits (NRZI), drops the stuffed ones, notices the end of
the packet and hands bytes to the host. It has two programs for that, an edge detector and a
decoder. The transmitter gets a 2-bit code from the host for each bit and turns it into J, K or the
end of the packet. The host works out the checksum, the stuffing and the levels of what it sends. It
has time for that, because the whole packet is in the queue before it starts.

This is the electrical part of USB and not a USB device. A device has to answer within a few bit
times, and a host behind an SPI port can't decide anything that fast.

The names, for low speed: J is D+ low and D- high, which is also how the line rests. K is the other
way around. SE0 is both low. A packet is SYNC (0x80, lowest bit first, which makes KJKJKJKK on the
wire), the PID byte (four bits that say what kind of packet it is, and their complement), the
payload, a CRC16 of the payload, and the end of the packet: SE0 for two bit times and J for one.
From SYNC to the checksum the bits are stuffed (a 0 after every six ones) and NRZI encoded (a 0
changes the line, a 1 leaves it as it is). The functions below say exactly that, and the theorems in
`Corollary.Proofs.Usb` compare the machines with them.

## Clock

1.5 Mbit/s doesn't divide 25 MHz evenly. The programs are written for a core clock of 24 MHz, with
16 clocks per bit: the transmitter at divider 4 (four execution cycles per bit), the edge detector
at divider 2 (eight), and the decoder at the full clock.

## Pins

The transmitter drives D+ on GPIO 5 and D- on GPIO 6 and lets go of them between packets. The
receiver reads D+ on GPIO 15 and D- on GPIO 16, inverted through GPIO_ININV, because that is what
the programs of Pico-PIO-USB expect.
-/

namespace Corollary.Programs

open Corollary.Asm

/-! ## Pins, machines and clock -/

/-- The transmitter's D+. -/
def usbTxDp : Nat := 5
/-- The transmitter's D-. -/
def usbTxDm : Nat := 6
/-- The machine that the transmitter runs on in the scenarios and proofs. -/
def usbTxSm : Nat := 0
/-- The receiver's D+. -/
def usbRxDp : Nat := 15
/-- The receiver's D-. -/
def usbRxDm : Nat := 16

/-- The core clock that the programs are written for, in Hz. -/
def usbClockHz : Nat := 24000000
/-- Bits per second of low speed USB. -/
def usbBitRate : Nat := 1500000
/-- Clocks per bit: 16. -/
def usbBitCycles : Nat := usbClockHz / usbBitRate
/-! ## The states of the line -/

/-- The levels of D+ and D- during one bit. -/
structure UsbSym where
  dp : Bool
  dm : Bool
  deriving DecidableEq, Repr, Inhabited

/-- J: D+ low, D- high. This is also how the line rests. -/
def usbJ : UsbSym := ⟨false, true⟩
/-- K: D+ high, D- low. -/
def usbK : UsbSym := ⟨true, false⟩
/-- SE0: both low. -/
def usbSE0 : UsbSym := ⟨false, false⟩

/-- Swaps the two levels: J becomes K, and K becomes J. -/
def UsbSym.flip (s : UsbSym) : UsbSym := ⟨s.dm, s.dp⟩

/-! ## From bytes to levels -/

/-- The bits of some bytes in the order in which USB sends them, the lowest of each byte first. -/
def bytesBitsLsb (bs : List (BitVec 8)) : List Bool := bs.flatMap lsbBits

/-- The bytes in a list of bits, the lowest bit first. If fewer than eight are left at the end, they
are dropped. -/
def bytesOfBitsLsb (bits : List Bool) : List (BitVec 8) :=
  (List.range (bits.length / 8)).map fun j =>
    (List.range 8).foldl (fun acc i => if bits.getD (8 * j + i) false then acc ||| (1 <<< i) else acc) 0

/-- One step of USB's checksum. The polynomial is 0x8005, with its bits reversed (0xA001), because
the lowest bit of each byte comes first. -/
def crc16Step (crc : BitVec 16) (b : Bool) : BitVec 16 :=
  if crc.getLsbD 0 != b then (crc >>> 1) ^^^ 0xA001 else crc >>> 1

/-- USB's checksum of a list of bits: it starts with all ones and is inverted at the end. It is sent
lowest bit first. -/
def crc16 (bits : List Bool) : BitVec 16 := ~~~(bits.foldl crc16Step 0xFFFF)

/-- The byte that every packet starts with. -/
def usbSync : BitVec 8 := 0x80
/-- The packet type DATA0. -/
def usbPidData0 : BitVec 4 := 0x3
/-- The packet type DATA1. A sender alternates between DATA0 and DATA1, so that a lost packet is
noticed. -/
def usbPidData1 : BitVec 4 := 0xB

/-- The PID byte: the packet type in the low four bits, and its complement above. -/
def usbPidByte (pid : BitVec 4) : BitVec 8 := (~~~pid) ++ pid

/-- The bits of a DATA packet before stuffing: SYNC, PID, payload and the checksum of the payload. -/
def usbDataPacketBits (pid : BitVec 4) (payload : List (BitVec 8)) : List Bool :=
  let body := bytesBitsLsb payload
  lsbBits usbSync ++ lsbBits (usbPidByte pid) ++ body ++ lsbBits (crc16 body)

/-- Bit stuffing: a 0 after every six ones in a row, also if the data ends with them. -/
def usbStuff (bits : List Bool) : List Bool :=
  (bits.foldl (fun (acc, ones) b =>
    let ones := if b then ones + 1 else 0
    if ones = 6 then (acc ++ [b, false], 0) else (acc ++ [b], ones)) (([] : List Bool), 0)).1

/-- NRZI, starting from a line at rest: a 0 changes the line, a 1 leaves it as it is. -/
def usbNrzi (bits : List Bool) : List UsbSym :=
  (bits.foldl (fun (acc, cur) b =>
    let s := if b then cur else cur.flip
    (acc ++ [s], s)) (([] : List UsbSym), usbJ)).1

/-- The levels of a DATA packet on the wires, from SYNC through the checksum. -/
def usbDataSymbols (pid : BitVec 4) (payload : List (BitVec 8)) : List UsbSym :=
  usbNrzi (usbStuff (usbDataPacketBits pid payload))

/-- The end of a packet: SE0 for two bit times, then J for one. -/
def usbEop : List UsbSym := [usbSE0, usbSE0, usbJ]

/-! ## The programs

They take all three machines and all 32 words of the program memory: the transmitter is at addresses
0 to 4, the edge detector at 5 to 21, and the NRZI decoder at 22 to 31.

All three are programs of Pico-PIO-USB (Copyright (c) 2021-2024 sekigon-gonnoc, MIT licence, see
`THIRD_PARTY_NOTICES.md`), instruction for instruction: `usb_edge_detector`, `usb_nrzi_decoder` and
the transmitter `usb_tx_dmdp`. `Corollary.Proofs.Pioasm` proves that the words are the same. The two
of the receiver expect inverted inputs, which GPIO_ININV gives them. For the transmitter the host's
2-bit codes are jump targets, so one `out pc, 2` reads the next code and goes straight to the
instruction that drives it. -/

/-- The machine of the edge detector. -/
def usbEdgeSm : Nat := 1
/-- The machine of the NRZI decoder. -/
def usbDecSm : Nat := 2
/-- Where the transmitter is in memory. It has to be 0, because the host's codes are addresses. -/
def usbTxOrigin : Nat := 0
/-- Where the edge detector is in memory. -/
def usbEdgeOrigin : Nat := 5
/-- Where the NRZI decoder is in memory. -/
def usbDecOrigin : Nat := 22

/-- Execution cycles per bit of the transmitter: an instruction and three cycles of delay. -/
def usbTxExecPerBit : Nat := 4
/-- The transmitter's divider at 24 MHz: 4. -/
def usbTxDiv : Nat := usbBitCycles / usbTxExecPerBit
/-- The edge detector's divider at 24 MHz: 2, for eight execution cycles per bit. -/
def usbEdgeDiv : Nat := usbBitCycles / 8
/-- The decoder runs at the full clock. -/
def usbDecDiv : Nat := 1

/-- The side-set value for SE0. Bit 0 is D+ and bit 1 is D-. -/
def usbSideSE0 : Nat := 0
/-- The side-set value for J. -/
def usbSideJ : Nat := 2
/-- The side-set value for K. -/
def usbSideK : Nat := 1

/-- The transmitter. Code 0 goes to address 0, which drives SE0 for two bit times, raises interrupt
0 and runs on into address 1, the J that ends the packet. Code 1 is J, code 3 is K, and code 2 lets
go of the lines. `start` turns the drivers on. -/
def usbTxProgram : Program :=
  { name := "usb_tx", sidesetCount := 2, wrapTarget := some "j", wrap := some "start"
    lines :=
      [ { label := some "eop", stmt := .irq false false 0 false, side := some usbSideSE0, delay := 7 }
      , { label := some "j", stmt := .out .pc 2, side := some usbSideJ, delay := 3 }
      , { label := some "release", stmt := .set .pindirs 0, side := some usbSideJ, delay := 3 }
      , { label := some "k", stmt := .out .pc 2, side := some usbSideK, delay := 3 }
      , { label := some "start", stmt := .set .pindirs 3, side := some usbSideJ } ] }

/-- The edge detector of Pico-PIO-USB. It waits for the start of a packet and then triggers the
decoder once per bit (interrupt 4), setting its clock again at every rising edge of its jump pin.
Interrupt 3 says that a packet has begun, and interrupt 2 that it has ended. -/
def usbEdgeProgram : Program :=
  { name := "usb_edge", wrapTarget := some "pin_still_low", wrap := some "wrap_end"
    lines :=
      [ { label := some "eop", stmt := .irq false true 2 false }
      , { label := some "start", stmt := .jmp .pin "start" }
      , { stmt := .irq false false 3 false, delay := 1 }
      , { label := some "pin_still_low", stmt := .irq false false 4 false, delay := 1 }
      , { label := some "pin_low", stmt := .jmp .pin "pin_went_high" }
      , { stmt := .jmp .pin "pin_went_high" }
      , { label := some "pin_went_low", stmt := .jmp .pin "pin_went_high" }
      , { stmt := .jmp .pin "pin_went_high" }
      , { stmt := .jmp .pin "pin_went_high" }
      , { label := some "wrap_end", stmt := .jmp .pin "pin_went_high" }
      , { label := some "pin_still_high", stmt := .mov .x .none .isr, delay := 1 }
      , { stmt := .jmp .decX "eop" }
      , { label := some "pin_went_high", stmt := .mov .isr .none .null, delay := 1 }
      , { stmt := .irq false false 4 false }
      , { stmt := .in_ .pins 1 }
      , { stmt := .jmp .pin "pin_still_high" }
      , { stmt := .jmp .always "pin_went_low" } ] }

/-- The NRZI decoder of Pico-PIO-USB. At each trigger it takes a 1 if the line has kept its level
and a 0 if it has changed (X remembers the last level). After six ones the next bit is a stuffed 0,
and it drops it. The OSR is full of ones, and that is where the ones come from. -/
def usbDecProgram : Program :=
  { name := "usb_nrzi", wrapTarget := some "set_y", wrap := some "flip"
    lines :=
      [ { label := some "set_y", stmt := .set .y 6 }
      , { label := some "irq_wait", stmt := .wait true .irq 4 }
      , { stmt := .jmp .notY "flip" }
      , { stmt := .jmp .pin "pin_high" }
      , { label := some "pin_low", stmt := .jmp .notX "k1" }
      , { label := some "j1", stmt := .in_ .null 1 }
      , { label := some "flip", stmt := .mov .x .invert .x }
      , { label := some "pin_high", stmt := .jmp .notX "j1" }
      , { label := some "k1", stmt := .in_ .osr 1 }
      , { stmt := .jmp .decY "irq_wait" } ] }

/-- The transmitter on its machine: side-set writes D+ and D-, `set pindirs` turns both on or off,
and the codes are taken from the bottom of each word, with autopull every 32 bits. After loading,
the lines are let go. -/
def usbTx : Firmware :=
  { program := usbTxProgram
    config := withWrap usbTxProgram
      { clkdiv := BitVec.ofNat 16 usbTxDiv
        shift := { outShiftRight := true, autopull := true, pullThresh := 0 }
        pins := { sidesetBase := BitVec.ofNat 5 usbTxDp, sidesetCount := 2
                  setBase := BitVec.ofNat 5 usbTxDp, setCount := 2 } }
    init := [ .set .pindirs 0 ]
    pins := [("dp", usbTxDp), ("dm", usbTxDm)] }

/-- The edge detector: its jump pin is D+ and its input pin D-, both inverted. It starts at `start`. -/
def usbEdge : Firmware :=
  { program := usbEdgeProgram
    config := withWrap usbEdgeProgram
      { clkdiv := BitVec.ofNat 16 usbEdgeDiv
        exec := { jmpPin := BitVec.ofNat 5 usbRxDp }
        shift := { inShiftRight := false, autopush := false }
        pins := { inBase := BitVec.ofNat 5 usbRxDm } }
    inInv := (1 <<< usbRxDp) ||| (1 <<< usbRxDm)
    entry := some "start"
    pins := [("dp", usbRxDp), ("dm", usbRxDm)] }

/-- The decoder: its jump pin is D-, inverted. Bits are shifted in with the lowest first and pushed
every 32. Before it starts, the OSR is filled with ones and X is cleared. -/
def usbDec : Firmware :=
  { program := usbDecProgram
    config := withWrap usbDecProgram
      { clkdiv := BitVec.ofNat 16 usbDecDiv
        exec := { jmpPin := BitVec.ofNat 5 usbRxDm }
        shift := { inShiftRight := true, autopush := true, pushThresh := 0 } }
    init := [ .mov .osr .invert .null, .set .x 0 ]
    inInv := (1 <<< usbRxDp) ||| (1 <<< usbRxDm)
    pins := [("dm", usbRxDm)] }

/-! ## The host's side: codes to send, words that came in -/

/-- The transmitter's code for a level: 1 for J, 3 for K. -/
def usbTxCode (s : UsbSym) : Nat := if s == usbK then 3 else 1

/-- The codes for a packet: one for each bit, then the end of the packet (0) and "let go" (2),
filled up with 2s to a whole word. -/
def usbTxCodes (syms : List UsbSym) : List Nat :=
  let cs := syms.map usbTxCode ++ [0, 2]
  cs ++ List.replicate ((16 - cs.length % 16) % 16) 2

/-- The codes as FIFO words, sixteen in each, the first at the bottom. -/
def usbTxCodeWords (syms : List UsbSym) : List Word :=
  let cs := usbTxCodes syms
  (List.range (cs.length / 16)).map fun j =>
    BitVec.ofNat 32 (((cs.drop (16 * j)).take 16).zipIdx.foldl (fun acc (c, i) => acc + (c <<< (2 * i))) 0)

/-- What the host pushes for a DATA packet. At most four words, so that all of it is in the queue
before it starts. -/
def usbDataTxWords (pid : BitVec 4) (payload : List (BitVec 8)) : List Word :=
  usbTxCodeWords (usbDataSymbols pid payload)

/-- The bits in the receiver's words. The full words come first, each with its lowest bit first. The
last word has only `k` bits, at its top, because the host pushed it when the ISR held `k` bits. -/
def usbRxBits (full : List Word) (last : Word) (k : Nat) : List Bool :=
  full.flatMap (fun w => (List.range 32).map w.getLsbD) ++ (List.range k).map fun i => last.getLsbD (32 - k + i)

/-- Our CRC16 agrees with the catalogue of CRCs (CRC-16/USB), which gives 0xB4C8 for the text
`123456789`. -/
theorem crc16_check_vector :
    crc16 (bytesBitsLsb [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]) = 0xB4C8 := by
  decide +kernel

/-- The checksum of any byte followed by its own checksum is always 0x4FFE, so a receiver can check
a message without taking it apart. (The USB specification writes this number as 0x800D, with its
bits in the other order and inverted.) -/
theorem crc16_residual :
    ∀ b : BitVec 8, crc16 (lsbBits b ++ lsbBits (crc16 (lsbBits b))) = 0x4FFE := by
  decide +kernel

/-- The USB firmware that `corollary emit` writes. Each program is assembled from address 0; load
them at `usbTxOrigin`, `usbEdgeOrigin` and `usbDecOrigin`. -/
def usbAll : List (String × Firmware) :=
  [ ("usb_tx", usbTx), ("usb_edge", usbEdge), ("usb_nrzi", usbDec) ]

/-- The transmitter assembles. -/
theorem usbTx_assembles : usbTx.assembles = true := by decide
/-- The edge detector assembles. -/
theorem usbEdge_assembles : usbEdge.assembles = true := by decide
/-- The decoder assembles. -/
theorem usbDec_assembles : usbDec.assembles = true := by decide

end Corollary.Programs
