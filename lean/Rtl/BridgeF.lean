import Rtl.BridgeE
set_option linter.all false

/-!
# Matching autopull, instruction execution and side-set

One attempt at an instruction has three parts: autopull may fill the output shift register, the
instruction does its work, and the side-set writes its pins. `attempt_eq` says that all three
together do the same in `Rtl.Spec` as in the model.
-/

namespace Rtl.Bridge
open Corollary
open Rtl.Spec (R Ctl)

variable (e : E) (d : BitVec 16) (c : Ctl) (s : R) (o : Rest) (tx rx : Fifo) (env : SMEnv)

/-- Both sides agree on when autopull takes a word. -/
theorem refills_eq (h : Sees e tx rx) (w : BitVec 16) (hw : Spec.isPull w = false) :
    Spec.refills e w s = decide (e.autopull = true ∧ s.osrCnt.toNat ≥ thresh e.pullThresh ∧ ¬ tx.isEmpty = true) := by
  have hle : decide (Spec.thr e.pullThresh ≤ s.osrCnt) = decide (thresh e.pullThresh ≤ s.osrCnt.toNat) :=
    decide_eq_decide.mpr (by rw [BitVec.le_def, thr_toNat])
  unfold Spec.refills
  rw [hw, hle, h.txEmpty]
  rcases Bool.eq_false_or_eq_true tx.isEmpty with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true e.autopull with h2 | h2 <;> simp [h1, h2]

/-- Both sides agree on the machine and its TX FIFO after autopull has taken a word, if it takes
one. -/
theorem refill_eq (h : Sees e tx rx) (w : BitVec 16) (hw : Spec.isPull w = false) :
    autopullRefill (cfgOf e d) (smOf c s o tx rx) =
      smOf c (Spec.refill e w s) o (if Spec.refills e w s then tx.drop else tx) rx := by
  have hr := refills_eq e s tx rx h w hw
  unfold autopullRefill Spec.refill
  by_cases hc : e.autopull = true ∧ s.osrCnt.toNat ≥ thresh e.pullThresh ∧ ¬ tx.isEmpty = true
  · have hb : Spec.refills e w s = true := by rw [hr]; exact decide_eq_true hc
    have hq : (cfgOf e d).shift.autopull = true ∧ (smOf c s o tx rx).osrCnt ≥ thresh (cfgOf e d).shift.pullThresh ∧
        ¬ (smOf c s o tx rx).tx.isEmpty = true := hc
    rw [if_pos hq, hb]
    have : e.txHead = tx.peek := h.txHead (by simpa using hc.2.2)
    simp [smOf, this]
  · have hb : Spec.refills e w s = false := by rw [hr]; exact decide_eq_false hc
    have hq : ¬ ((cfgOf e d).shift.autopull = true ∧ (smOf c s o tx rx).osrCnt ≥ thresh (cfgOf e d).shift.pullThresh ∧
        ¬ (smOf c s o tx rx).tx.isEmpty = true) := hc
    rw [if_neg hq, hb]; rfl

/-- `mov` from `status` sees how full the FIFO is after autopull, on both sides. -/
theorem status_eq (h : Sees e tx rx) (w : BitVec 16) (hw : Spec.isPull w = false) (s' : R) :
    Spec.status e (Spec.refills e w s) =
      statusValue (cfgOf e d) (smOf c s' o (if Spec.refills e w s then tx.drop else tx) rx) := by
  have hr := refills_eq e s tx rx h w hw
  unfold Spec.status statusValue
  have hl : ((if e.statusSel then e.rxLevel else if Spec.refills e w s then e.txLevel - 1#3 else e.txLevel) :
      BitVec 3).toNat = (if e.statusSel then rx.level else
        (if Spec.refills e w s then tx.drop else tx).level) := by
    rcases Bool.eq_false_or_eq_true e.statusSel with h1 | h1 <;> simp only [h1, if_true, if_false, Bool.false_eq_true]
    · exact h.rxLevel
    · rcases Bool.eq_false_or_eq_true (Spec.refills e w s) with h2 | h2 <;>
        simp only [h2, if_true, if_false, Bool.false_eq_true]
      · have hne : tx.isEmpty = false := by
          have := of_decide_eq_true (hr ▸ h2); simpa using this.2.2
        have hpos : 0 < tx.level := by
          unfold Fifo.level; cases hd : tx.data with
          | nil => simp [Fifo.isEmpty, hd] at hne
          | cons a l => simp
        have hlt := e.txLevel.isLt
        have htl := h.txLevel
        have hdrop : tx.drop.level = tx.level - 1 := by simp [Fifo.drop, Fifo.level]
        rw [hdrop, ← htl, BitVec.toNat_sub]; simp; omega
      · exact h.txLevel
  have hsel : (if (cfgOf e d).exec.statusSel then
        (smOf c s' o (if Spec.refills e w s then tx.drop else tx) rx).rx.level
      else (smOf c s' o (if Spec.refills e w s then tx.drop else tx) rx).tx.level) =
      (if e.statusSel then rx.level else (if Spec.refills e w s then tx.drop else tx).level) := rfl
  rw [hsel, ← hl]
  simp only [BitVec.lt_def]; rfl

/-- **One attempt at an instruction agrees**, autopull and side-set included. -/
theorem attempt_eq (hf : Fresh s) (hp0 : s.txPop = false) (h : Sees e tx rx) (hp : env.pinsIn = e.pinsIn)
    (k : BitVec 2) (w : BitVec 16) (r : R)
    (hr : r = Spec.applySideSet e (w.extractLsb' 8 5)
      (Spec.execOp e k (Spec.refill e w s) (Spec.status e (Spec.refills e w s)) w)) :
    (let m := execOp (cfgOf e d) k.toNat env (shOf s)
        (if isPull w then smOf c s o tx rx else autopullRefill (cfgOf e d) (smOf c s o tx rx)) (decodeOp w)
     { m with sh := applySideSet (cfgOf e d) (splitDs (cfgOf e d) (w.extractLsb' 8 5)) m.sh }) =
      resOf c r o (if r.txPop then tx.drop else tx) rx := by
  have key : ∀ r1 : R, r = Spec.applySideSet e (w.extractLsb' 8 5) r1 →
      ∀ txA, txA = (if r1.txPop then tx.drop else tx) →
      (let m := resOf c r1 o txA rx
       { m with sh := applySideSet (cfgOf e d) (splitDs (cfgOf e d) (w.extractLsb' 8 5)) m.sh }) =
        resOf c r o (if r.txPop then tx.drop else tx) rx := by
    intro r1 h1 txA hA
    have hpop : r.txPop = r1.txPop := by
      rw [h1]; unfold Spec.applySideSet; split
      · split <;> rfl
      · rfl
    rw [hpop, ← hA, h1, side_other, applySideSet_eq e d r1]; rfl
  rcases Bool.eq_false_or_eq_true (Spec.isPull w) with hw | hw
  · have hnr : Spec.refills e w s = false := by unfold Spec.refills; rw [hw]; rfl
    have hrs : Spec.refill e w s = s := by unfold Spec.refill; rw [hnr]; rfl
    rw [hnr, hrs] at hr
    have hm := isPull_eq w ▸ hw
    rw [hm]
    simp only [if_true]
    rw [execOp_pull e d c s o tx rx env hf hp0 h (Spec.status e false) k w hw]
    exact key _ hr _ rfl
  · have hm : isPull w = false := isPull_eq w ▸ hw
    rw [hm]
    simp only [Bool.false_eq_true, if_false]
    rw [refill_eq e d c s o tx rx h w hw]
    have hsh : shOf s = shOf (Spec.refill e w s) := by unfold Spec.refill; split <;> rfl
    have hf' : Fresh (Spec.refill e w s) := by
      unfold Spec.refill; split
      · exact ⟨hf.1, hf.2, hf.3, hf.4⟩
      · exact hf
    have hpop : (Spec.refill e w s).txPop = Spec.refills e w s := by
      unfold Spec.refill; split <;> simp_all
    rw [hsh, execOp_eq e d c (Spec.refill e w s) o (if Spec.refills e w s then tx.drop else tx) rx env hf' hp
      h.rxFull _ (status_eq e d c s o tx rx h w hw _) k w hw]
    exact key _ hr _ (by rw [txPop_keep e _ k _ w hw, hpop])

end Rtl.Bridge
