import Corollary.Scenario
import Corollary.Programs.Spi

/-!
# Simulating SPI

`spi_loopback` and `spi_modes` have the controller on machine 0 talk to itself, with a wire from
MOSI to MISO. The first is mode 0 with three bytes, the second one byte in each of the other modes.
Mode 1 is `spi_cpha1` as loaded. Mode 3 is the same program after the host has set SCK's bit in
GPIO_OUTINV. Mode 2 keeps that and loads `spi_cpha0` above the first program. The machine is off
while its settings change, and each byte is read back.

`spi_link` has both ends on the chip: the target on machine 1, the controller on machine 0, and
wires between them (see `Corollary.Programs.Spi`). The first transfer has two bytes each way with a
pause between them, so the target has to wait with its next bit already on MISO. The second has one
byte, so the target takes a word for a byte that never comes and has to drop it when CS_n goes high.
The host queues the target's bytes before it selects it with `spiSelect`, and at the end it reads
both RX FIFOs.
-/

namespace Corollary

/-- Three bytes in mode 0, with MOSI wired to MISO. -/
def scSpiLoopback : Scenario :=
  let fw := Programs.spi 2 8
  let sm := Programs.spiSm
  let (ops, t) := loadFirmware sm fw none 400 hostGap
  let ops := ops ++ [enableOp (1 <<< sm) t]
  let t := t + hostGap
  let words : List Word := [0x9C000000, 0x0F000000, 0x81000000]
  let pushes := words.zipIdx.map fun (w, i) => (t + i * hostGap, HostOp.write (Reg.txf sm) w)
  let t := t + 3 * hostGap + 3 * 8 * 4 * 2 + 100
  let reads := [(t, HostOp.read (Reg.rxf sm)), (t + hostGap, .read (Reg.rxf sm)),
                (t + 2 * hostGap, .read (Reg.rxf sm)), (t + 3 * hostGap, .read Reg.fstat)]
  { name := "spi_loopback", cycles := t + 4 * hostGap + 10, host := ops ++ pushes ++ reads,
    env := .loopback [(Programs.spiMosi, Programs.spiMiso)] }

open Programs

/-- One byte in each of the modes 1, 3 and 2, with MOSI wired to MISO. -/
def scSpiModes : Scenario :=
  let sm := spiSm
  let (ops0, t0) := loadFirmware sm (spiMode false true 2 8) none 400 writeGap
  -- one byte: enable, push, wait for the frame, read it back
  let byte (w : Word) : List HostAct :=
    [.w Reg.ctrl (BitVec.ofNat 32 (1 <<< sm)), .w (Reg.txf sm) w, .pause 200, .r (Reg.rxf sm), .w Reg.ctrl 0]
  let (ops1, t1) := schedule t0 (
    byte 0x9C000000 ++                                                      -- mode 1
    [.w Reg.gpioOutInv (BitVec.ofNat 32 (1 <<< spiSck))] ++ byte 0x0F000000)  -- mode 3
  let (ops2, t2) := loadFirmware sm ((spiMode true false 2 8).at spiCpha1Program.lines.length) none t1 writeGap
  let (ops3, t) := schedule t2 (byte 0x81000000 ++ [.r Reg.fstat])          -- mode 2
  { name := "spi_modes", cycles := t + 10, host := ops0 ++ ops1 ++ ops2 ++ ops3,
    env := .loopback [(spiMosi, spiMiso)] }

/-- Controller and target talk to each other: two bytes each way, then one. -/
def scSpiLink : Scenario :=
  let (ops0, t0) := loadFirmware spiTargetSm (spiTarget 1) none 400 writeGap
  let (ops1, t1) := loadFirmware spiSm (spiLinkController 4) none t0 writeGap
  let txT (b : Nat) : HostAct := .w (Reg.txf spiTargetSm) (BitVec.ofNat 32 (b <<< 24))
  let txC (b : Nat) : HostAct := .w (Reg.txf spiSm) (BitVec.ofNat 32 (b <<< 24))
  -- one byte takes 8 SCK periods of 16 core clocks
  let cs (w : Word) : HostAct := .w (Reg.smInstr spiSm) w
  let acts : List HostAct :=
    [ txT 0x5A, txT 0xC3,
      .w Reg.ctrl (BitVec.ofNat 32 ((1 <<< spiSm) ||| (1 <<< spiTargetSm))),
      cs spiSelect, txC 0x9C, txC 0x0F, .pause 200,
      cs spiDeselect, txT 0x7E,
      cs spiSelect, txC 0x81, .pause 200,
      cs spiDeselect ] ++
    List.replicate 3 (HostAct.r (Reg.rxf spiTargetSm)) ++ List.replicate 3 (HostAct.r (Reg.rxf spiSm)) ++
    [ .r Reg.fstat ]
  let (ops2, t) := schedule t1 acts
  { name := "spi_link", cycles := t + 10, host := ops0 ++ ops1 ++ ops2, env := .loopback spiLinkWires }

/-- The scenarios of this file, for `corollary emit`. -/
def spiScenarios : List Scenario := [scSpiLoopback, scSpiModes, scSpiLink]

end Corollary
