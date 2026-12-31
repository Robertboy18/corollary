import Corollary.Scenario
import Corollary.Programs.Crc

/-!
# Simulating CRCs

Four checksums of the text `123456789`, two at a time. Machines 0 and 1 run the one-instruction
program together, each with its own polynomial: first CRC-32 (lowest bit first) and CRC-15 for CAN
(highest bit first), then CRC-16 for USB and CRC-7 for SD cards. The host sets both registers, sends
the text to both machines and reads the results. The Verilog has to give the same values as the
model, so the check values of the catalogue are tested on the hardware description too.
-/

namespace Corollary

open Programs

/-- What the host does for one CRC on each machine: set up, send the text, read the result. -/
def crcRoundActs (c0 c1 : CrcSpec) : List HostAct :=
  [ .w Reg.ctrl 0,
    .w (Reg.smShiftCtrl 0) (crcStream c0).config.shift.toWord, .w (Reg.smCrcPoly 0) c0.poly,
    .w (Reg.smShiftCtrl 1) (crcStream c1).config.shift.toWord, .w (Reg.smCrcPoly 1) c1.poly,
    .w (Reg.smCrc 0) c0.init, .w (Reg.smCrc 1) c1.init, .w Reg.ctrl 3 ] ++
  (checkString.flatMap fun b =>
    [HostAct.w (Reg.txf 0) (crcByteWord c0 b), HostAct.w (Reg.txf 1) (crcByteWord c1 b)]) ++
  [ .pause 100, .r (Reg.smCrc 0), .r (Reg.smCrc 1), .r Reg.flevel ]

/-- CRC-32 next to CRC-15/CAN, then CRC-16/USB next to CRC-7/MMC. -/
def scCrc : Scenario :=
  let (ops0, t0) := loadFirmware 0 (crcStream crc32) none 400 writeGap
  let (ops1, t1) := loadFirmware 1 (crcStream crc15Can) none t0 writeGap
  let (ops2, t) := schedule t1 (crcRoundActs crc32 crc15Can ++ crcRoundActs crc16Usb crc7Mmc)
  { name := "crc", cycles := t + hostGap, host := ops0 ++ ops1 ++ ops2, env := .stimulus [(0, 0)] }

/-- The scenarios of this file, for `corollary emit`. -/
def crcScenarios : List Scenario := [scCrc]

end Corollary
