import Rtl.BridgeD
set_option linter.all false

/-!
# Matching instruction execution

The instructions from the files before, put together: `execOp` does the same in `Rtl.Spec` as in the
model, for every 16-bit word. `pull` has a theorem of its own, because it looks after the FIFO
itself and autopull keeps out of it.
-/

namespace Rtl.Bridge
open Corollary
open Rtl.Spec (R Ctl)

variable (e : E) (d : BitVec 16) (c : Ctl) (s : R) (o : Rest) (tx rx : Fifo) (env : SMEnv)

/-- Whether the word is a `pull`. -/
def isPull (w : BitVec 16) : Bool := match (decode w).op with | .pull .. => true | _ => false

/-- Both sides agree on which words are a `pull`. -/
theorem isPull_eq (w : BitVec 16) : Spec.isPull w = isPull w := by
  unfold isPull Spec.isPull decode decodeOp
  rw [bit1]
  generalize w.getLsbD 7 = b7
  generalize w.extractLsb' 13 3 = op
  rcases bv3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases b7 <;> rfl

/-- An instruction that isn't a `pull` takes no word out of the TX FIFO itself. -/
theorem txPop_keep (k : BitVec 2) (st : Word) (w : BitVec 16) (h : Spec.isPull w = false) :
    (Spec.execOp e k s st w).txPop = s.txPop := by
  unfold Spec.isPull at h
  unfold Spec.execOp
  rcases bv3 (w.extractLsb' 13 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> simp [h0]
  · rfl
  · unfold Spec.execWait; repeat' split
    all_goals rfl
  · unfold Spec.execIn; dsimp only; repeat' split
    all_goals rfl
  · unfold Spec.execOut; dsimp only; repeat' split
    all_goals rfl
  · simp [h0] at h
    simp [h]
    unfold Spec.execPush; repeat' split
    all_goals rfl
  · unfold Spec.execMov; dsimp only; repeat' split
    all_goals rfl
  · unfold Spec.execIrq; dsimp only; repeat' split
    all_goals rfl
  · unfold Spec.execSet; repeat' split
    all_goals rfl

/-- **Any instruction other than `pull` agrees.** -/
theorem execOp_eq (hf : Fresh s) (hp : env.pinsIn = e.pinsIn) (hrx : e.rxFull = rx.isFull) (st : Word)
    (hst : st = statusValue (cfgOf e d) (smOf c s o tx rx)) (k : BitVec 2) (w : BitVec 16)
    (hw : Spec.isPull w = false) :
    execOp (cfgOf e d) k.toNat env (shOf s) (smOf c s o tx rx) (decodeOp w) =
      resOf c (Spec.execOp e k s st w) o tx rx := by
  unfold Spec.isPull at hw
  unfold decodeOp Spec.execOp
  simp only [bit1] at hw ⊢
  rcases bv3 (w.extractLsb' 13 3) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> simp only [h0]
  · exact execJmp_eq e d c s o tx rx env hf hp _ _
  · exact execWait_eq e d c s o tx rx env hf hp k _ _ _
  · exact execIn_eq e d c s o tx rx env hf hp hrx _ _
  · exact execOut_eq e d c s o tx rx hf _ _
  · have : w.getLsbD 7 = false := by simpa [h0] using hw
    simp only [this]
    exact execPush_eq e d c s o tx rx hf hrx _ _
  · exact execMov_eq e d c s o tx rx env hf hp st hst _ _ _
  · exact execIrq_eq c s o tx rx hf k _ _ _
  · exact execSet_eq e d c s o tx rx hf _ _

/-- **A `pull` does the same on both sides.** -/
theorem execOp_pull (hf : Fresh s) (hp : s.txPop = false) (h : Sees e tx rx) (st : Word) (k : BitVec 2)
    (w : BitVec 16) (hw : Spec.isPull w = true) :
    execOp (cfgOf e d) k.toNat env (shOf s) (smOf c s o tx rx) (decodeOp w) =
      resOf c (Spec.execOp e k s st w) o (if (Spec.execOp e k s st w).txPop then tx.drop else tx) rx := by
  unfold Spec.isPull at hw
  have h0 : w.extractLsb' 13 3 = 4#3 := by
    have := (Bool.and_eq_true _ _ ▸ hw).1; exact eq_of_beq this
  have h7 : w.getLsbD 7 = true := by rw [← bit1]; exact (Bool.and_eq_true _ _ ▸ hw).2
  unfold decodeOp Spec.execOp
  simp only [bit1, h0, h7]
  exact execPull_eq e d c s o tx rx hf hp h _ _

end Rtl.Bridge
