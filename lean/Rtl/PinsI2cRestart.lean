import Rtl.PinsI2cSniff

/-!
# Detecting a repeated START

A repeated START begins a new transfer without a STOP before it. This is the third theorem on the
I2C sniffer, with the programs, the target and the session of `Rtl/PinsI2cSniff.lean`. It ends after
the second byte, without a STOP. The other two theorems have the STOP, and its five words, 326
clocks each, would take the memory of this evaluation over 6 GB.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- **A repeated START, overheard at the pins.** The controller sends the byte `b`, a repeated START
and then the address byte 0x84, which are the first ten words of `i2cRestartWords`. For every `b`
the sniffer reports `b` with its acknowledge, the repeated START, and 0x84 with its acknowledge. The
target has received both bytes, and the controller has read both back from the bus. -/
theorem pins_i2c_sniff_restart (b : BitVec 8) :
    let run := onPins (i2cSniffW ((i2cRestartWords b).take 10)) 600 (fastI2c.env [])
    (∀ o ∈ run.1, pinDrive i2cFastSda o ≠ some true ∧ pinDrive i2cFastScl o ≠ some true) ∧
      (rxOfR run.2.1.chip i2cSniffSm).map i2cSniffEvent = [.byte b false, .restart, .byte 0x84 false] ∧
      (slaveOf run.2.2).map I2cSlave.received = some [b.toNat, 0x84] ∧ rxOfR run.2.1.chip i2cSm = [b.setWidth 32, 0x84] := by
  have h := i2c_run fastI2c 3 ((fastI2c.startSeq.map fun w _ => w) ++ [fun b => i2cData b false true])
    ((fastI2c.restartSeq ++ [i2cAddrW]).map fun w _ => w) [] 600
    (fun b rx m _ => decide ((rx i2cSniffSm).map i2cSniffEvent = [.byte b false, .restart, .byte 0x84 false]) &&
      (decide (m.map I2cSlave.received = some [b.toNat, 0x84]) && rx i2cSm == [b.setWidth 32, 0x84])) (by decide)
    (L := i2cSniffLoadW) (st := i2cSniffLoaded) i2c_sniff_boots (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) b
  have h2 := Bool.and_eq_true_iff.mp h.2
  have h3 := Bool.and_eq_true_iff.mp h2.2
  exact ⟨h.1, of_decide_eq_true h2.1, of_decide_eq_true h3.1, eq_of_beq h3.2⟩

end Rtl.Chip
