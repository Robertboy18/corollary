import Rtl.BridgeC

/-!
# Matching `mov` and side-set

`mov` is the last of the instructions. After it comes the side-set, the few pins that an instruction
can write on the side. Five bits of each instruction are shared by the delay and the side-set value,
and the settings say how they are split.
-/

set_option linter.all false

namespace Rtl.Bridge
open Corollary
open Rtl.Spec (R Ctl)

variable (e : E) (d : BitVec 16) (c : Ctl) (s : R) (o : Rest) (tx rx : Fifo) (env : SMEnv)

/-- `mov` agrees, if the value of `status` does. -/
theorem execMov_eq (hf : Fresh s) (hp : env.pinsIn = e.pinsIn) (st : Word)
    (hst : st = statusValue (cfgOf e d) (smOf c s o tx rx)) (k : BitVec 3) (p : BitVec 2) (r : BitVec 3) :
    execMov (cfgOf e d) env (shOf s) (smOf c s o tx rx) (MovDst.ofBits k) (MovOp.ofBits p) (MovSrc.ofBits r) =
      resOf c (Spec.execMov e s k p r st) o tx rx := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hsrc : Spec.movSource e s r st = movSource (cfgOf e d) env (smOf c s o tx rx) (MovSrc.ofBits r) := by
    rcases bv3 r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inPins_eq e d env hp
    case inr.inr.inr.inr.inr.inl => exact hst
    all_goals rfl
  have hop : ∀ a : Word, Spec.movApply p a a.reverse = movApply (MovOp.ofBits p) a := by
    intro a; rcases bv2 p with rfl | rfl | rfl | rfl <;> rfl
  unfold Spec.execMov execMov
  simp only [hsrc, hop]
  generalize movApply (MovOp.ofBits p) (movSource (cfgOf e d) env (smOf c s o tx rx) (MovSrc.ofBits r)) = v
  rcases bv3 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [MovDst.ofBits, resOf, smOf, shOf, rxOf, h1, h2, h3, h4, writeOut_eq e d]

/-! ### Side-set -/

/-- Settings with only the two fields that the split depends on. -/
def dsEnv (a : Bool) (n : BitVec 3) : E where
  wrapBottom := 0
  wrapTop := 0
  jmpPin := 0
  sideEn := a
  sidePindir := false
  statusSel := false
  statusN := 0
  autopush := false
  autopull := false
  inRight := false
  outRight := false
  pushThresh := 0
  pullThresh := 0
  crcIn := false
  crcOut := false
  crcRight := false
  outBase := 0
  setBase := 0
  sidesetBase := 0
  inBase := 0
  outCount := 0
  setCount := 0
  sidesetCount := n
  crcPoly := 0
  pinsIn := 0
  fetch := 0
  txEmpty := false
  txLevel := 0
  txHead := 0
  rxFull := false
  rxLevel := 0

/-- The split agrees for every setting and every value of the five bits. That's few enough to try
them all. -/
theorem split_table : ∀ (a : Bool) (n : BitVec 3) (ds : BitVec 5),
    Spec.sideEnable (dsEnv a n) ds = (splitDs (cfgOf (dsEnv a n) 0) ds).sideEnable ∧
    Spec.sideData (dsEnv a n) ds = (splitDs (cfgOf (dsEnv a n) 0) ds).sideData ∧
    (Spec.delay (dsEnv a n) ds).toNat = (splitDs (cfgOf (dsEnv a n) 0) ds).delay := by decide

/-- Both sides take the delay/side-set field apart in the same way, for all settings. -/
theorem split_eq (ds : BitVec 5) :
    Spec.sideEnable e ds = (splitDs (cfgOf e d) ds).sideEnable ∧
    Spec.sideData e ds = (splitDs (cfgOf e d) ds).sideData ∧
    (Spec.delay e ds).toNat = (splitDs (cfgOf e d) ds).delay :=
  split_table e.sideEn e.sidesetCount ds

/-- The side-set writes the same pins. -/
theorem applySideSet_eq (ds : BitVec 5) :
    shOf (Spec.applySideSet e ds s) = applySideSet (cfgOf e d) (splitDs (cfgOf e d) ds) (shOf s) := by
  obtain ⟨h1, h2, -⟩ := split_eq e d ds
  have hc : (Spec.sideCount e != 0#3) = decide (min e.sidesetCount.toNat 5 > 0) := by
    unfold Spec.sideCount; generalize e.sidesetCount = v; revert v; decide
  have hw : ∀ p : Word, Spec.sideSet e ds p =
      writePins e.sidesetBase (min e.sidesetCount.toNat 5) ((splitDs (cfgOf e d) ds).sideData.setWidth 32) p := by
    intro p
    have : ((Spec.sideCount e).setWidth 6).toNat = min e.sidesetCount.toNat 5 := by
      rw [← sideCount_toNat]; simp; omega
    unfold Spec.sideSet
    rw [writePins_eq _ _ (by rw [this]; omega), this, h2]
  unfold Spec.applySideSet applySideSet
  rw [h1, hc]
  simp only [hw]
  generalize splitDs (cfgOf e d) ds = q
  by_cases ha : q.sideEnable = true ∧ min (cfgOf e d).pins.sidesetCount.toNat 5 > 0
  · have hb : (q.sideEnable && decide (min e.sidesetCount.toNat 5 > 0)) = true := by simpa [cfgOf] using ha
    simp only [if_pos ha, if_pos hb]
    rcases Bool.eq_false_or_eq_true e.sidePindir with hd | hd <;> simp [hd, shOf, cfgOf]
  · have hb : ¬ (q.sideEnable && decide (min e.sidesetCount.toNat 5 > 0)) = true := by simpa [cfgOf] using ha
    simp only [if_neg ha, if_neg hb]

/-- The side-set changes the shared pins and nothing else. -/
theorem side_other (ds : BitVec 5) :
    resOf c (Spec.applySideSet e ds s) o tx rx =
      { resOf c s o tx rx with sh := shOf (Spec.applySideSet e ds s) } := by
  unfold Spec.applySideSet
  split
  · split <;> rfl
  · rfl
end Rtl.Bridge
