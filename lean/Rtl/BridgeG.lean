import Rtl.BridgeF
set_option linter.all false

/-!
# Matching a full execution cycle

`SM.tick` also decides what comes after the instruction: where the program goes next, how long to
wait, and what to do if the instruction has to be tried again. `tick_eq` says that all of `SM.tick`
is the `tick` of `Rtl.Spec`.
-/

namespace Rtl.Bridge
open Corollary
open Rtl.Spec (R Ctl)

variable (e : E) (d : BitVec 16) (c : Ctl) (s : R) (o : Rest) (tx rx : Fifo) (env : SMEnv)

/-- Both sides execute the same word. -/
theorem word_eq (hfetch : env.imem c.pc = e.fetch) :
    (smOf c s o tx rx).currentWord env = Spec.word e c := by
  unfold SMState.currentWord Spec.word smOf
  rcases Bool.eq_false_or_eq_true c.execValid with h | h <;> simp [h, hfetch]

/-- Before the instruction the RX FIFO is as it was. -/
theorem rxOf_fresh (hf : Fresh s) : rxOf s rx = rx := by unfold rxOf; rw [hf.rxPush]; rfl

/-- The end of `SM.tick`: what an attempt `r` at the instruction with the delay and side-set bits
`ds` does to the state. -/
def commitM (cfg : SMConfig) (st1 : SMState) (ds : BitVec 5) (r : ExecResult) : SMState × Shared :=
  if r.stalled then ({ r.s with stalled := true }, r.sh)
  else
    let fromExec := st1.execPending.isSome
    let pcNext : BitVec 5 :=
      match r.jumpTo with
      | some t => t
      | none =>
          if fromExec then st1.pc
          else if st1.pc = cfg.exec.wrapTop then cfg.exec.wrapBottom else st1.pc + 1
    ({ r.s with
        pc := pcNext
        delay := if st1.hostExec ∨ r.execNext.isSome then 0 else (splitDs cfg ds).delay
        execPending := r.execNext
        hostExec := false
        irqSetDone := false
        stalled := false }, r.sh)

/-- One attempt in the model: execute, then side-set. `st1` is the machine after autopull. -/
def attemptM (cfg : SMConfig) (k : Nat) (env : SMEnv) (sh : Shared) (st1 : SMState) (w : BitVec 16) : ExecResult :=
  let m := execOp cfg k env sh st1 (decodeOp w)
  { m with sh := applySideSet cfg (splitDs cfg (w.extractLsb' 8 5)) m.sh }

/-- An execution cycle of the model, `SM.tick`, is a delay cycle, or an attempt at the instruction
(`attemptM`) and then the end of the cycle (`commitM`). -/
theorem tick_def (cfg : SMConfig) (k : Nat) (env : SMEnv) (sh : Shared) (st : SMState) :
    SM.tick cfg k env sh st =
      if st.delay > 0 ∧ ¬ st.hostExec then ({ st with delay := st.delay - 1 }, sh)
      else commitM cfg (if isPull (st.currentWord env) then st else autopullRefill cfg st)
        ((st.currentWord env).extractLsb' 8 5)
        (attemptM cfg k env sh (if isPull (st.currentWord env) then st else autopullRefill cfg st)
          (st.currentWord env)) := by
  unfold SM.tick
  split
  · rfl
  · rfl

/-- **The model's execution cycle is the one on bit vectors.** -/
theorem tick_eq (hf : Fresh s) (hp0 : s.txPop = false) (h : Sees e tx rx) (hp : env.pinsIn = e.pinsIn)
    (hfetch : env.imem c.pc = e.fetch) (k : BitVec 2) :
    SM.tick (cfgOf e d) k.toNat env (shOf s) (smOf c s o tx rx) =
      (smOf (Spec.tick e k c s).1 (Spec.tick e k c s).2 o
        (if (Spec.tick e k c s).2.txPop then tx.drop else tx) (rxOf (Spec.tick e k c s).2 rx),
       shOf (Spec.tick e k c s).2) := by
  by_cases hd : c.delay ≠ 0#5 ∧ c.hostExec = false
  · -- delay countdown
    have h1 : (smOf c s o tx rx).delay > 0 ∧ ¬ (smOf c s o tx rx).hostExec = true := by
      refine ⟨?_, by simp [smOf, hd.2]⟩
      show 0 < c.delay.toNat
      have := hd.1
      rcases Nat.eq_zero_or_pos c.delay.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) this
      · exact h0
    have h2 : (c.delay != 0#5 && !c.hostExec) = true := by simp [hd.1, hd.2]
    rw [tick_def]
    unfold Spec.tick
    rw [if_pos h1, if_pos h2]
    have h3 : (c.delay - 1#5).toNat = c.delay.toNat - 1 := by
      have : 0 < c.delay.toNat := h1.1
      have := c.delay.isLt
      rw [BitVec.toNat_sub]; simp; omega
    simp only [hp0, rxOf_fresh s rx hf, Bool.false_eq_true, if_false]
    simp [smOf, h3]
  · have h1 : ¬ ((smOf c s o tx rx).delay > 0 ∧ ¬ (smOf c s o tx rx).hostExec = true) := by
      intro ⟨a, b⟩
      apply hd
      refine ⟨?_, by simpa [smOf] using b⟩
      intro h0; rw [show (smOf c s o tx rx).delay = c.delay.toNat from rfl, h0] at a; simp at a
    have h2 : ¬ (c.delay != 0#5 && !c.hostExec) = true := by
      intro a; apply hd; simpa using a
    rw [tick_def]
    unfold Spec.tick
    rw [if_neg h1, if_neg h2]
    -- one attempt
    have hw := word_eq e c s o tx rx env hfetch
    have ha := attempt_eq e d c s o tx rx env hf hp0 h hp k (Spec.word e c) (Spec.attempt e k c s) rfl
    simp only at ha
    have hds := (split_eq e d ((Spec.word e c).extractLsb' 8 5)).2.2
    rw [hw]
    have ha' : attemptM (cfgOf e d) k.toNat env (shOf s)
        (if isPull (Spec.word e c) then smOf c s o tx rx else autopullRefill (cfgOf e d) (smOf c s o tx rx))
        (Spec.word e c) = _ := ha
    rw [ha']
    generalize hr : Spec.attempt e k c s = r at *
    -- commit
    have hexec : (if isPull (Spec.word e c) then smOf c s o tx rx
        else autopullRefill (cfgOf e d) (smOf c s o tx rx)).execPending = (smOf c s o tx rx).execPending := by
      split
      · rfl
      · unfold autopullRefill; split <;> rfl
    have hpc : (if isPull (Spec.word e c) then smOf c s o tx rx
        else autopullRefill (cfgOf e d) (smOf c s o tx rx)).pc = c.pc := by
      split
      · rfl
      · unfold autopullRefill; split <;> rfl
    have hho : (if isPull (Spec.word e c) then smOf c s o tx rx
        else autopullRefill (cfgOf e d) (smOf c s o tx rx)).hostExec = c.hostExec := by
      split
      · rfl
      · unfold autopullRefill; split <;> rfl
    unfold commitM
    dsimp only
    rw [hexec, hpc, hho]
    rcases Bool.eq_false_or_eq_true r.stalled with hs | hs
    · have : (resOf c r o (if r.txPop then tx.drop else tx) rx).stalled = true := hs
      rw [if_pos this]
      unfold Spec.commit
      simp only [hs, if_true]
      rfl
    · have : ¬ (resOf c r o (if r.txPop then tx.drop else tx) rx).stalled = true := by
        show ¬ r.stalled = true; rw [hs]; simp
      rw [if_neg this]
      unfold Spec.commit
      simp only [hs, Bool.false_eq_true, if_false]
      have hv : (smOf c s o tx rx).execPending.isSome = c.execValid := by
        unfold smOf; rcases Bool.eq_false_or_eq_true c.execValid with h | h <;> simp [h]
      rw [hv]
      rcases Bool.eq_false_or_eq_true r.jump with hj | hj <;>
        rcases Bool.eq_false_or_eq_true r.exec with hx | hx <;>
        rcases Bool.eq_false_or_eq_true c.execValid with hev | hev <;>
        rcases Bool.eq_false_or_eq_true c.hostExec with hhe | hhe <;>
        simp [resOf, smOf, rxOf, shOf, hj, hx, hev, hhe, hds] <;> rfl

end Rtl.Bridge
