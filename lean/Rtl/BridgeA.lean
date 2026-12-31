import Corollary.Tick
import Rtl.Step
set_option linter.all false

/-!
# Matching helper functions

Ten files, `Rtl.BridgeA` to `Rtl.BridgeJ`, prove that the state machine of `Rtl.Spec`, which is
written on bit vectors, does the same as the model in `Corollary.SM`. This first one does the small
functions that everything else uses: counts, masks, rotations, shifts, the CRC and the interrupt
flags.
-/

namespace Rtl.Bridge
open Corollary

/-- Bit `k` of a vector is set if the vector of just this bit is 1. -/
theorem bit1 {n : Nat} (v : BitVec n) (k : Nat) : (v.extractLsb' k 1 == 1#1) = v.getLsbD k := by
  have : v.extractLsb' k 1 = BitVec.ofBool (v.getLsbD k) := by
    ext i hi
    have : i = 0 := by omega
    subst this
    simp
  rw [this]; cases v.getLsbD k <;> rfl

/-- `thr` is the model's `thresh`. -/
theorem thr_toNat (t : BitVec 5) : (Spec.thr t).toNat = thresh t := by revert t; decide
/-- `thr` is the model's `bitCount` too. -/
theorem thr_toNat' (t : BitVec 5) : (Spec.thr t).toNat = bitCount t := by revert t; decide
/-- A threshold is at most 32. -/
theorem thresh_le (t : BitVec 5) : thresh t ≤ 32 := by revert t; decide
/-- A shift is at most 32 bits. -/
theorem bitCount_le (t : BitVec 5) : bitCount t ≤ 32 := by revert t; decide

/-- `sat32` adds and stops at 32. -/
theorem sat32_toNat (a b : BitVec 6) : (Spec.sat32 a b).toNat = min 32 (a.toNat + b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  have e : (a.setWidth 7 + b.setWidth 7).toNat = a.toNat + b.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth]; omega
  unfold Spec.sat32
  split <;> rename_i h <;> rw [BitVec.lt_def, e] at h <;> simp at h
  · simp; omega
  · rw [BitVec.toNat_add]; omega

/-- 32 minus a count doesn't wrap around. -/
theorem sub32 (n : BitVec 6) (h : n.toNat ≤ 32) : (32#6 - n).toNat = 32 - n.toNat := by
  rw [BitVec.toNat_sub]; simp; omega
/-- 32 minus a count of five bits doesn't wrap around. -/
theorem sub32' (b : BitVec 5) : (32#6 - b.setWidth 6).toNat = 32 - b.toNat := by
  have := b.isLt
  rw [sub32] <;> simp <;> omega

/-- `Spec.lowMask` is the model's `lowMask`, for up to 32 bits. -/
theorem lowMask_eq (n : BitVec 6) (h : n.toNat ≤ 32) : Spec.lowMask n = Corollary.lowMask n.toNat := by
  unfold Spec.lowMask Corollary.lowMask
  rw [BitVec.ushiftRight_eq', sub32 n h]; rfl

/-- Rotating to the left agrees. -/
theorem rotl_eq (v : Word) (b : BitVec 5) : Spec.rotl v b = v.rotateLeft b.toNat := by
  have := b.isLt
  unfold Spec.rotl
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', sub32', BitVec.rotateLeft_def, Nat.mod_eq_of_lt this]
/-- Rotating to the right agrees. -/
theorem rotr_eq (v : Word) (b : BitVec 5) : Spec.rotr v b = v.rotateRight b.toNat := by
  have := b.isLt
  unfold Spec.rotr
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', sub32', BitVec.rotateRight_def, Nat.mod_eq_of_lt this]

/-- Writing a group of pins agrees. -/
theorem writePins_eq (base : BitVec 5) (n : BitVec 6) (h : n.toNat ≤ 32) (v p : Word) :
    Spec.writePins base n v p = Corollary.writePins base n.toNat v p := by
  unfold Spec.writePins Corollary.writePins
  rw [rotl_eq, rotl_eq, lowMask_eq n h]

/-- `Spec.readPin` is the model's `readPin`. -/
theorem readPin_eq (p : Word) (k : BitVec 5) : Spec.readPin p k = Corollary.readPin p k.toNat := by
  have := k.isLt
  unfold Spec.readPin Corollary.readPin
  rw [bit1, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, Nat.mod_eq_of_lt this]; rfl
/-- Reading a pin relative to a base agrees, wrapping around after 31. -/
theorem readPin_add (p : Word) (a b : BitVec 5) :
    Spec.readPin p (a + b) = Corollary.readPin p (a.toNat + b.toNat) := by
  rw [readPin_eq, BitVec.toNat_add]; unfold Corollary.readPin; simp

/-- `Spec.shiftIn` is the model's `shiftIn`, for up to 32 bits. -/
theorem shiftIn_eq (r : Bool) (isr v : Word) (n : BitVec 6) (h : n.toNat ≤ 32) :
    Spec.shiftIn r isr n v = Corollary.shiftIn r isr n.toNat v := by
  unfold Spec.shiftIn Corollary.shiftIn
  rw [lowMask_eq n h, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.shiftLeft_eq', sub32 n h]
/-- The bits that are shifted out agree. -/
theorem outBits_eq (r : Bool) (osr : Word) (n : BitVec 6) (h : n.toNat ≤ 32) :
    Spec.outBits r osr n = (Corollary.shiftOut r osr n.toNat).1 := by
  unfold Spec.outBits Corollary.shiftOut
  rw [lowMask_eq n h, BitVec.ushiftRight_eq', sub32 n h]; cases r <;> rfl
/-- What is left after shifting out agrees. -/
theorem outRest_eq (r : Bool) (osr : Word) (n : BitVec 6) :
    Spec.outRest r osr n = (Corollary.shiftOut r osr n.toNat).2 := by
  unfold Spec.outRest Corollary.shiftOut
  rw [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']; cases r <;> rfl

/-- One bit through the CRC agrees. -/
theorem crcStep_eq (r : Bool) (poly crc : Word) (b : Bool) :
    Spec.crcStep r poly crc b = Corollary.crcStep r poly crc b := by
  unfold Spec.crcStep Corollary.crcStep
  rw [bit1, bit1]; rfl
/-- The CRC register after a shift agrees. -/
theorem crcFeed_eq (cfg : SMConfig) (en : Bool) (n : BitVec 6) (b : Bool) (crc : Word) :
    Spec.crcFeed cfg.shift.crcRight cfg.crcPoly en n b crc = Corollary.crcFeed cfg en n.toNat b crc := by
  have : (n == 1#6) = decide (n.toNat = 1) := by revert n; decide
  unfold Spec.crcFeed Corollary.crcFeed
  rw [this, crcStep_eq]; simp

/-- The interrupt flag that an index means agrees, for every machine and index. -/
theorem irqIndex_eq : ∀ (k : BitVec 2) (idx : BitVec 5),
    (Spec.irqIndex k idx).toNat = Corollary.irqIndex k.toNat idx := by decide
/-- Reading an interrupt flag agrees. -/
theorem flag_eq (f : BitVec 8) (k : BitVec 3) : Spec.flag f k = f.getLsbD k.toNat := by
  unfold Spec.flag; rw [bit1, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]; rfl
/-- Raising an interrupt flag agrees. -/
theorem setFlag_eq (f : BitVec 8) (k : BitVec 3) : Spec.setFlag f k = Corollary.setFlag f k.toNat := by
  unfold Spec.setFlag Corollary.setFlag; rw [BitVec.shiftLeft_eq']; rfl
/-- Clearing an interrupt flag agrees. -/
theorem clearFlag_eq (f : BitVec 8) (k : BitVec 3) : Spec.clearFlag f k = Corollary.clearFlag f k.toNat := by
  unfold Spec.clearFlag Corollary.clearFlag; rw [BitVec.shiftLeft_eq']; rfl

end Rtl.Bridge
