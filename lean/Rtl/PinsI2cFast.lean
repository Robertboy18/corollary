import Rtl.PinsI2c

/-!
# Fast-mode I2C pins

The same as `Rtl/PinsI2c.lean` for the image `i2c_fast`, at divider 1 and on the I2C row of the Tiny
Tapeout Pmod pins, SDA on `uio[3]` and SCL on `uio[2]`. The session, the target and what we look at
are the same. The host leaves the bus free for two table entries after the STOP.

At divider 1 SCL runs at 781 kHz, twice the rate of fast mode. A host on a real bus sets divider 2,
and for that `Corollary.Proofs.I2cFast` has the bus timing in the model.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The writes of a host that does the transfer `words` with the fast mode I2C controller: four
words before the machine is on, the others after. -/
def i2cFastW (words : List Word) : List (BitVec 7 × Word) := bootW i2cSm (i2cFast 1) (words.take 4) (words.drop 4)

/-- **A write at the pins, with the emitted image.** For every byte `b`, at the end the target has
received the address byte 0x84 and then `b`, and no interrupt flag is up. In no clock since reset
has the chip driven SDA or SCL high. -/
theorem pins_i2c_fast_write (b : BitVec 8) :
    let run := onPins (i2cFastW (i2cWriteWords fastI2c b)) 400 (fastI2c.env [])
    (∀ o ∈ run.1, pinDrive i2cFastSda o ≠ some true ∧ pinDrive i2cFastScl o ≠ some true) ∧
      (slaveOf run.2.2).map I2cSlave.received = some [0x84, b.toNat] ∧ run.2.1.chip.top.ch_irq_0 = 0#8 := by
  have h := i2c_run fastI2c 2 ((fastI2c.startSeq ++ [i2cAddrW]).map fun w _ => w)
    ((fun b => i2cData b true true) :: fastI2c.stopSeq.map fun w _ => w) [] 400
    (fun b _ m irq => decide (m.map I2cSlave.received = some [0x84, b.toNat]) && irq == 0#8) (by decide)
    (L := loadW i2cSm (i2cFast 1)) (st := loaded i2cSm (i2cFast 1))
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) b
  exact ⟨h.1, of_decide_eq_true (Bool.and_eq_true_iff.mp h.2).1, eq_of_beq (Bool.and_eq_true_iff.mp h.2).2⟩

/-- **A read at the pins, with the emitted image.** For every byte `b` that the target holds, the RX
FIFO holds the address byte 0x85, as the controller read it back from the bus, and then `b`. The
interrupt flags at the end and the open drain are as in `pins_i2c_fast_write`. -/
theorem pins_i2c_fast_read (b : BitVec 8) :
    let run := onPins (i2cFastW (i2cReadWords fastI2c)) 400 (fastI2c.env [b])
    (∀ o ∈ run.1, pinDrive i2cFastSda o ≠ some true ∧ pinDrive i2cFastScl o ≠ some true) ∧
      rxOfR run.2.1.chip i2cSm = [0x85, b.setWidth 32] ∧ run.2.1.chip.top.ch_irq_0 = 0#8 := by
  have h := i2c_run fastI2c 2 ((fastI2c.startSeq ++ [i2cAddrR]).map fun w _ => w)
    ((fun _ => i2cData 0xFF true true) :: fastI2c.stopSeq.map fun w _ => w) [fun v => v] 400
    (fun b rx _ irq => rx i2cSm == [0x85, b.setWidth 32] && irq == 0#8) (by decide)
    (L := loadW i2cSm (i2cFast 1)) (st := loaded i2cSm (i2cFast 1))
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) b
  exact ⟨h.1, eq_of_beq (Bool.and_eq_true_iff.mp h.2).1, eq_of_beq (Bool.and_eq_true_iff.mp h.2).2⟩

end Rtl.Chip
