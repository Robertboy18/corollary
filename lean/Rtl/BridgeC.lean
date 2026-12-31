import Rtl.BridgeB

/-!
# Matching `pull`, `in` and `out`

These three move words between the FIFOs, the shift registers and the pins, so we also need to say
what a machine sees of a FIFO: whether it's empty or full, how many words are in it, and the first
word (`Sees`). With that, `pull`, `in` and `out` do the same in `Rtl.Spec` as in the model.
-/

set_option linter.all false

namespace Rtl.Bridge
open Corollary
open Rtl.Spec (R Ctl)

variable (e : E) (d : BitVec 16) (c : Ctl) (s : R) (o : Rest) (tx rx : Fifo) (env : SMEnv)

/-- `in pins` and `mov` read the same pins. -/
theorem inPins_eq (hp : env.pinsIn = e.pinsIn) :
    Spec.rotr e.pinsIn e.inBase = inPins (cfgOf e d) env := by rw [rotr_eq, inPins, hp]; rfl

/-- What the machine sees of its FIFOs is what is in the model's FIFOs. -/
structure Sees (e : E) (tx rx : Fifo) : Prop where
  txEmpty : e.txEmpty = tx.isEmpty
  txLevel : e.txLevel.toNat = tx.level
  txHead : tx.isEmpty = false → e.txHead = tx.peek
  rxFull : e.rxFull = rx.isFull
  rxLevel : e.rxLevel.toNat = rx.level

/-- `pull` agrees, and so does the TX FIFO after it. -/
theorem execPull_eq (hf : Fresh s) (hp : s.txPop = false) (h : Sees e tx rx) (f b : Bool) :
    execPull (cfgOf e d) (shOf s) (smOf c s o tx rx) f b =
      resOf c (Spec.execPull e s f b) o (if (Spec.execPull e s f b).txPop then tx.drop else tx) rx := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hlt : decide (s.osrCnt < Spec.thr e.pullThresh) = decide (s.osrCnt.toNat < thresh e.pullThresh) :=
    decide_eq_decide.mpr (by rw [BitVec.lt_def, thr_toNat])
  simp only [execPull, Spec.execPull, hlt, h.txEmpty, smOf, cfgOf]
  rcases Bool.eq_false_or_eq_true tx.isEmpty with hr | hr <;>
    by_cases hc : s.osrCnt.toNat < thresh e.pullThresh <;>
    rcases Bool.eq_false_or_eq_true e.autopull with ha | ha <;> cases f <;> cases b <;>
    simp [hc, hr, ha, hp, resOf, smOf, shOf, rxOf, h1, h2, h3, h4] <;>
    exact (h.txHead hr).symm

/-- An `in` does the same on both sides, with autopush or without. -/
theorem execIn_eq (hf : Fresh s) (hp : env.pinsIn = e.pinsIn) (hrx : e.rxFull = rx.isFull)
    (k : BitVec 3) (n : BitVec 5) :
    execIn (cfgOf e d) env (shOf s) (smOf c s o tx rx) (InSrc.ofBits k) n =
      resOf c (Spec.execIn e s k n) o tx rx := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hsrc : (if k = 0#3 then Spec.rotr e.pinsIn e.inBase else if k = 1#3 then s.x else if k = 2#3 then s.y
      else if k = 6#3 then s.isr else if k = 7#3 then s.osr else 0#32) =
      inSource (cfgOf e d) env (smOf c s o tx rx) (InSrc.ofBits k) := by
    rcases bv3 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inPins_eq e d env hp
    all_goals rfl
  have hle : decide (Spec.thr e.pushThresh ≤ Spec.sat32 s.isrCnt (Spec.thr n)) =
      decide (thresh e.pushThresh ≤ min 32 (s.isrCnt.toNat + bitCount n)) :=
    decide_eq_decide.mpr (by rw [BitVec.le_def, thr_toNat, sat32_toNat, thr_toNat'])
  have hn : (Spec.thr n).toNat ≤ 32 := by rw [thr_toNat']; exact bitCount_le n
  unfold Spec.execIn execIn
  simp only [hsrc, hle, hrx, shiftIn_eq _ _ _ _ hn, bit1]
  generalize inSource (cfgOf e d) env (smOf c s o tx rx) (InSrc.ofBits k) = v
  have hcrc : Spec.crcFeed e.crcRight e.crcPoly e.crcIn (Spec.thr n) (v.getLsbD 0) s.crc =
      crcFeed (cfgOf e d) (cfgOf e d).shift.crcIn (bitCount n) (v.getLsbD 0) s.crc := by
    rw [← thr_toNat']; exact crcFeed_eq (cfgOf e d) _ _ _ _
  rw [hcrc, thr_toNat']
  simp only [cfgOf, smOf]
  by_cases hc : thresh e.pushThresh ≤ min 32 (s.isrCnt.toNat + bitCount n) <;>
    rcases Bool.eq_false_or_eq_true rx.isFull with hr | hr <;>
    rcases Bool.eq_false_or_eq_true e.autopush with ha | ha <;>
    simp only [hc, hr, ha, resOf, smOf, shOf, rxOf, h1, h2, h3, h4, sat32_toNat, thr_toNat', ge_iff_le,
      and_true, true_and, and_false, false_and, if_true, if_false, Bool.true_and, Bool.false_and,
      decide_true, decide_false, Bool.false_eq_true, BitVec.toNat_ofNat, Nat.zero_mod] <;> rfl

/-- An `out` does the same on both sides. -/
theorem execOut_eq (hf : Fresh s) (k : BitVec 3) (n : BitVec 5) :
    execOut (cfgOf e d) (shOf s) (smOf c s o tx rx) (OutDst.ofBits k) n =
      resOf c (Spec.execOut e s k n) o tx rx := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hle : decide (Spec.thr e.pullThresh ≤ s.osrCnt) = decide (thresh e.pullThresh ≤ s.osrCnt.toNat) :=
    decide_eq_decide.mpr (by rw [BitVec.le_def, thr_toNat])
  have hn : (Spec.thr n).toNat ≤ 32 := by rw [thr_toNat']; exact bitCount_le n
  unfold Spec.execOut execOut
  simp only [hle, outBits_eq _ _ _ hn, outRest_eq, bit1]
  have hcrc : ∀ v : Word, Spec.crcFeed e.crcRight e.crcPoly e.crcOut (Spec.thr n) (v.getLsbD 0) s.crc =
      crcFeed (cfgOf e d) (cfgOf e d).shift.crcOut (bitCount n) (v.getLsbD 0) s.crc := by
    intro v; rw [← thr_toNat']; exact crcFeed_eq (cfgOf e d) _ _ _ _
  rw [hcrc, thr_toNat']
  have hs : shiftOut (cfgOf e d).shift.outShiftRight (smOf c s o tx rx).osr (bitCount n) =
      shiftOut e.outRight s.osr (bitCount n) := rfl
  rw [hs]
  generalize shiftOut e.outRight s.osr (bitCount n) = q
  obtain ⟨v, w⟩ := q
  by_cases hc : (cfgOf e d).shift.autopull = true ∧ (smOf c s o tx rx).osrCnt ≥ thresh (cfgOf e d).shift.pullThresh
  · have hc' : (e.autopull && decide (thresh e.pullThresh ≤ s.osrCnt.toNat)) = true := by
      simpa [cfgOf, smOf] using hc
    rw [if_pos hc, if_pos hc']
    simp [resOf, smOf, shOf, rxOf, h2, h3, h4]
  · have hc' : ¬ (e.autopull && decide (thresh e.pullThresh ≤ s.osrCnt.toNat)) = true := by
      simpa [cfgOf, smOf] using hc
    rw [if_neg hc, if_neg hc']
    rcases bv3 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [OutDst.ofBits, resOf, smOf, shOf, rxOf, h1, h2, h3, h4, sat32_toNat, thr_toNat', writeOut_eq e d]

end Rtl.Bridge
