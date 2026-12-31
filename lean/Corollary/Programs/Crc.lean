import Corollary.Programs

/-!
# Computing CRCs as bits move

A CRC is the checksum that most wire protocols put at the end of a message, so that the receiver
notices a flipped bit. It is made one bit at a time, which is slow in software and nearly free in
hardware. So every state machine here has a CRC register next to its shift registers. If SHIFTCTRL
says so, each `in` or `out` of one bit also goes into it, and a program gets its checksum while it
sends or receives, without an extra instruction. It reads the register or sets it with `mov`
(`mov isr, ~crc`, `mov crc, ~null`). The polynomial is a register as well, so one unit is enough for
USB, CAN, Ethernet, SD cards, SMBus and Modbus.

The firmware in this file is the smallest one that uses it: a single instruction, `out null, 1`,
with autopull every eight bits. Each word that the host sends puts one byte through the CRC, and the
host reads the result from the machine's CRC register. `CrcSpec` describes a CRC the way the
catalogue of CRCs does, and the theorems in `Corollary.Proofs.Crc` put the catalogue's test string
through the chip.
-/

namespace Corollary.Programs

open Corollary.Asm

/-- A CRC as the catalogue describes it, with the numbers where our register has them: in the low
bits for a CRC that shifts right, aligned to bit 31 for one that shifts left. -/
structure CrcSpec where
  /-- The name that the catalogue has for this CRC. -/
  name : String
  /-- The lowest bit of each byte goes in first, and the register shifts right (the catalogue says
  "reflected"). -/
  right : Bool
  /-- Width in bits. -/
  width : Nat
  /-- The polynomial without its leading term. -/
  poly : Word
  /-- What the register starts with. -/
  init : Word
  /-- What the result is xored with at the end. -/
  xorout : Word
  /-- The CRC of the text `123456789`, which the catalogue gives for each of them as a test. -/
  check : Word

/-- The CRC as the catalogue writes it, from what is in the register. -/
def CrcSpec.result (c : CrcSpec) (reg : Word) : Word :=
  let v := if c.right then reg else reg >>> (32 - c.width)
  (v ^^^ c.xorout) &&& (BitVec.allOnes 32 >>> (32 - c.width))

/-- CRC-32, as in Ethernet and zip files. -/
def crc32 : CrcSpec :=
  { name := "CRC-32/ISO-HDLC", right := true, width := 32, poly := 0xEDB88320,
    init := 0xFFFFFFFF, xorout := 0xFFFFFFFF, check := 0xCBF43926 }
/-- The checksum of USB data packets. -/
def crc16Usb : CrcSpec :=
  { name := "CRC-16/USB", right := true, width := 16, poly := 0xA001,
    init := 0xFFFF, xorout := 0xFFFF, check := 0xB4C8 }
/-- The checksum of Modbus, an industrial protocol over a serial line. -/
def crc16Modbus : CrcSpec :=
  { name := "CRC-16/MODBUS", right := true, width := 16, poly := 0xA001,
    init := 0xFFFF, xorout := 0, check := 0x4B37 }
/-- The short checksum of USB token packets. -/
def crc5Usb : CrcSpec :=
  { name := "CRC-5/USB", right := true, width := 5, poly := 0x14,
    init := 0x1F, xorout := 0x1F, check := 0x19 }

/-- The checksum of CAN frames. -/
def crc15Can : CrcSpec :=
  { name := "CRC-15/CAN", right := false, width := 15, poly := 0x4599 <<< 17,
    init := 0, xorout := 0, check := 0x059E }
/-- The checksum of SMBus, the I2C dialect of computer mainboards. -/
def crc8Smbus : CrcSpec :=
  { name := "CRC-8/SMBUS", right := false, width := 8, poly := 0x07 <<< 24,
    init := 0, xorout := 0, check := 0xF4 }
/-- The checksum of SD card commands. -/
def crc7Mmc : CrcSpec :=
  { name := "CRC-7/MMC", right := false, width := 7, poly := 0x09 <<< 25,
    init := 0, xorout := 0, check := 0x75 }

/-- The machine that the firmware runs on in the scenarios and proofs. -/
def crcSm : Nat := 0

/-- One instruction: throw a bit away. The CRC register sees it on the way. -/
def crcStreamProgram : Program :=
  { name := "crc_stream", lines := [ { stmt := .out .null 1 } ] }

/-- The streaming firmware for the CRC `c`. Autopull takes a new word every eight bits, in the order
of bits that `c` wants. Before the first byte the host sets the CRC register to `c.init`. -/
def crcStream (c : CrcSpec) (div : Nat := 1) : Firmware :=
  { program := crcStreamProgram
    config := withWrap crcStreamProgram
      { clkdiv := BitVec.ofNat 16 div
        shift := { autopull := true, pullThresh := 8, outShiftRight := c.right
                   crcOut := true, crcRight := c.right }
        crcPoly := c.poly } }

/-- The FIFO word that carries the byte `b`: in the low byte if the CRC shifts right, and in the top
one if it shifts left. -/
def crcByteWord (c : CrcSpec) (b : BitVec 8) : Word :=
  if c.right then b.setWidth 32 else b.setWidth 32 <<< 24

/-- The catalogue's test string. -/
def checkString : List (BitVec 8) := "123456789".toList.map fun ch => BitVec.ofNat 8 ch.toNat

/-- The CRC firmware that `corollary emit` writes. -/
def crcAll : List (String × Firmware) := [("crc_stream", crcStream crc32)]

/-- The program assembles. -/
theorem crcStream_assembles : (crcStream crc32).assembles = true := by decide

end Corollary.Programs
