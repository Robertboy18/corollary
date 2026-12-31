import Rtl.PinsI2c
import Corollary.Proofs.I2cSniff

/-!
# I2C sniffer pins

A sniffer listens on a bus and reports what goes over it. Here two programs run at once on the
Verilog. The fast-mode controller on machine 1, at divider 2 and so at 390.6 kHz, makes the traffic.
The image `i2c_sniff`, as `corollary emit` writes it, listens on the same two pins with machine 0 at
divider 1. `Firmware.at` moves it above the controller in the program memory. After a reset the host
loads both programs over the SPI port, queues four words for the controller, switches both machines
on in one write, sends the other words, one per 326 clocks, and leaves the port alone. The target is
the one of `Rtl/PinsI2c.lean`.

What we look at is the RX FIFO of the sniffer inside the chip at the end, decoded with
`i2cSniffEvent`, what the target received, the RX FIFO of the controller, and that the chip never
drives a bus line high. `Rtl/PinsI2cRestart.lean` has a repeated START.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The sniffer above the controller in the program memory. -/
def i2cSniffAt : Firmware := i2cSniff.at i2cFastProgram.lines.length

/-- The writes that load the I2C controller and the sniffer. -/
def i2cSniffLoadW : List (BitVec 7 × Word) := loadW i2cSm (i2cFast 2) ++ loadW i2cSniffSm i2cSniffAt

/-- The writes of a host that does the I2C transfer `words` with the sniffer listening. -/
def i2cSniffW (words : List Word) : List (BitVec 7 × Word) :=
  sessionW i2cSniffLoadW i2cSm (words.take 4) 3 (txW i2cSm (words.drop 4))

/-- The chip with both programs loaded and the machines off. -/
def i2cSniffLoaded : ChipState := loadedAll [(i2cSm, i2cFast 2), (i2cSniffSm, i2cSniffAt)]

/-- The host's writes lead to the chip `i2cSniffLoaded`. -/
theorem i2c_sniff_boots : Boots i2cSniffLoadW i2cSniffLoaded := ⟨by decide +kernel, by decide +kernel⟩

/-- **A write, overheard at the pins.** For every byte `b`, the sniffer reports the address byte
0x84 with its acknowledge, `b` with its acknowledge, and the STOP. The target has received both
bytes, and the controller has read both back from the bus. -/
theorem pins_i2c_sniff_write (b : BitVec 8) :
    let run := onPins (i2cSniffW (i2cWriteWords fastI2c b)) 300 (fastI2c.env [])
    (∀ o ∈ run.1, pinDrive i2cFastSda o ≠ some true ∧ pinDrive i2cFastScl o ≠ some true) ∧
      (rxOfR run.2.1.chip i2cSniffSm).map i2cSniffEvent = [.byte 0x84 false, .byte b false, .stop] ∧
      (slaveOf run.2.2).map I2cSlave.received = some [0x84, b.toNat] ∧ rxOfR run.2.1.chip i2cSm = [0x84, b.setWidth 32] := by
  have h := i2c_run fastI2c 3 ((fastI2c.startSeq ++ [i2cAddrW]).map fun w _ => w)
    ((fun b => i2cData b true true) :: fastI2c.stopSeq.map fun w _ => w) [] 300
    (fun b rx m _ => decide ((rx i2cSniffSm).map i2cSniffEvent = [.byte 0x84 false, .byte b false, .stop]) &&
      (decide (m.map I2cSlave.received = some [0x84, b.toNat]) && rx i2cSm == [0x84, b.setWidth 32])) (by decide)
    (L := i2cSniffLoadW) (st := i2cSniffLoaded) i2c_sniff_boots (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) b
  have h2 := Bool.and_eq_true_iff.mp h.2
  have h3 := Bool.and_eq_true_iff.mp h2.2
  exact ⟨h.1, of_decide_eq_true h2.1, of_decide_eq_true h3.1, eq_of_beq h3.2⟩

/-- **A read, overheard at the pins.** For every byte `b` that the target holds, the sniffer reports
the address byte 0x85 with its acknowledge, `b` not acknowledged, since the controller ends the
read, and the STOP. The RX FIFO of the controller holds 0x85 and `b`. -/
theorem pins_i2c_sniff_read (b : BitVec 8) :
    let run := onPins (i2cSniffW (i2cReadWords fastI2c)) 300 (fastI2c.env [b])
    (∀ o ∈ run.1, pinDrive i2cFastSda o ≠ some true ∧ pinDrive i2cFastScl o ≠ some true) ∧
      (rxOfR run.2.1.chip i2cSniffSm).map i2cSniffEvent = [.byte 0x85 false, .byte b true, .stop] ∧
      rxOfR run.2.1.chip i2cSm = [0x85, b.setWidth 32] := by
  have h := i2c_run fastI2c 3 ((fastI2c.startSeq ++ [i2cAddrR]).map fun w _ => w)
    ((fun _ => i2cData 0xFF true true) :: fastI2c.stopSeq.map fun w _ => w) [fun v => v] 300
    (fun b rx _ _ => decide ((rx i2cSniffSm).map i2cSniffEvent = [.byte 0x85 false, .byte b true, .stop]) &&
      rx i2cSm == [0x85, b.setWidth 32]) (by decide)
    (L := i2cSniffLoadW) (st := i2cSniffLoaded) i2c_sniff_boots (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) b
  have h2 := Bool.and_eq_true_iff.mp h.2
  exact ⟨h.1, of_decide_eq_true h2.1, eq_of_beq h2.2⟩

end Rtl.Chip
