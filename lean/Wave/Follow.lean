import Wave.Again
import Wave.Pins
import Rtl.ChipP

/-!
# Waiting words

A machine that takes its words with `pull` and never asks how many there are does the same whether
one word waits in its TX FIFO or several, and whether or not the host has read the words in its RX
FIFO. `tick_follows` says this for one cycle of a machine. The machine `a`, for which more words
wait, follows the machine `b`, for which they don't, as long as `b` doesn't have to wait for a word
and neither of the two has to wait for room.

`turn` is one clock of a machine while all others are off, together with what the host does to its
FIFOs in that clock. `step_like` and `Of.step` say that such a chip does nothing else.
-/

namespace Wave

open Corollary Corollary.Proofs
open Corollary.Lanes (stepSM_off push_eq)

/-! ## One cycle -/

/-- `a` is the machine `b`, but for the FIFOs and the debug flags. In its TX FIFO `more` words wait
behind those of `b`. Its RX FIFO got `early` words before those of `b`, and the host has taken
`gone` from it. -/
structure Follows (more early gone : List Word) (a b : SMState) : Prop where
  same : a = { b with tx := a.tx, rx := a.rx, stalled := a.stalled, txOver := a.txOver, rxUnder := a.rxUnder, rxStall := a.rxStall, txStall := a.txStall }
  tx : a.tx.data = b.tx.data ++ more
  rx : gone ++ a.rx.data = early ++ b.rx.data

/-- The result `a` of an instruction follows the result `b`: the machine as in `Follows`, and the
same shared state, the same wait and the same jump. Neither of the two hands over another
instruction to run. -/
structure FollowsRes (more early gone : List Word) (a b : ExecResult) : Prop where
  s : Follows more early gone a.s b.s
  sh : a.sh = b.sh
  stalled : a.stalled = b.stalled
  jumpTo : a.jumpTo = b.jumpTo
  nextA : a.execNext = none
  nextB : b.execNext = none

/-- **One instruction.** If the machine `a` follows `b`, it still does after both have executed the
same instruction. For that `b` must not wait for a word while there are more of them for `a` (`h1`),
and neither of the two may wait for room in the RX FIFO (`h2`, `h3`). -/
theorem execOp_follows {cfg : SMConfig} (hap : cfg.shift.autopull = false) (k : Nat) (env : SMEnv) (sh : Shared) {more early gone : List Word}
    {a b : SMState} (h : Follows more early gone a b) {op : Op} (hp : plain op = true)
    (h1 : more = [] ∨ (execOp cfg k env sh b op).s.txStall = false) (h2 : (execOp cfg k env sh b op).s.rxStall = false)
    (h3 : (execOp cfg k env sh a op).s.rxStall = false) :
    FollowsRes more early gone (execOp cfg k env sh a op) (execOp cfg k env sh b op) ∧
      (execOp cfg k env sh b op).s.execPending = b.execPending ∧ (execOp cfg k env sh b op).s.hostExec = b.hostExec := by
  obtain ⟨same, htx, hrx⟩ := h
  obtain ⟨tx, rx, z, o, u, r, t, rfl⟩ : ∃ tx rx z o u r t,
      a = { b with tx := tx, rx := rx, stalled := z, txOver := o, rxUnder := u, rxStall := r, txStall := t } :=
    ⟨a.tx, a.rx, a.stalled, a.txOver, a.rxUnder, a.rxStall, a.txStall, same⟩
  clear same
  cases op with
  | jmp c t => cases c <;> exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | wait pol src idx =>
      cases src with
      | irq =>
          simp only [execOp, execWait]
          split
          · exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · split <;> exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      | _ => exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | in_ src n =>
      have hs : inSource cfg env { b with tx := tx, rx := rx, stalled := z, txOver := o, rxUnder := u, rxStall := r, txStall := t } src =
          inSource cfg env b src := by cases src <;> rfl
      simp only [execOp, execIn, hs] at h2 h3 ⊢
      split at h2
      · rename_i hc
        rw [ite_eq_left hc] at h3 ⊢
        rw [ite_eq_left hc]
        split at h2
        · exact absurd h2 (by simp)
        · rename_i hb
          split at h3
          · exact absurd h3 (by simp)
          · rename_i ha
            rw [ite_eq_right ha, ite_eq_right hb]
            refine ⟨⟨⟨rfl, htx, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
            show gone ++ (rx.data ++ [_]) = early ++ (b.rx.data ++ [_])
            rw [← List.append_assoc, ← List.append_assoc, hrx]
      · rename_i hc
        rw [ite_eq_right hc, ite_eq_right hc]
        exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | out dst n =>
      simp only [execOp, execOut, hap, Bool.false_eq_true, false_and, ite_false]
      cases dst with
      | exec => exact absurd hp (by simp [plain])
      | _ => exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | push ifFull block res =>
      simp only [execOp, execPush] at h2 h3 ⊢
      split at h2
      · rename_i hc
        rw [ite_eq_left hc, ite_eq_left hc]
        exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · rename_i hc
        rw [ite_eq_right hc] at h3 ⊢
        rw [ite_eq_right hc]
        split at h2
        · split at h2 <;> exact absurd h2 (by simp)
        · rename_i hb
          split at h3
          · split at h3 <;> exact absurd h3 (by simp)
          · rename_i ha
            rw [ite_eq_right ha, ite_eq_right hb]
            refine ⟨⟨⟨rfl, htx, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
            show gone ++ (rx.data ++ [_]) = early ++ (b.rx.data ++ [_])
            rw [← List.append_assoc, ← List.append_assoc, hrx]
  | pull ifEmpty block res =>
      obtain rfl : block = true := hp
      simp only [execOp, execPull] at h1 ⊢
      split at h1
      · rename_i hc
        rw [ite_eq_left hc, ite_eq_left hc]
        exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · rename_i hc
        rw [ite_eq_right hc, ite_eq_right hc]
        split at h1
        · rename_i hb
          have hm : more = [] := h1.resolve_right (by simp)
          have ha : tx.isEmpty = true := by
            have : b.tx.data = [] := by simpa [Fifo.isEmpty] using hb
            simp only [Fifo.isEmpty] at htx ⊢
            rw [htx, this, hm]; rfl
          rw [ite_eq_left ha, ite_eq_left hb]
          exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · rename_i hb
          obtain ⟨w, l, hl⟩ : ∃ w l, b.tx.data = w :: l := by
            cases e : b.tx.data with
            | nil => exact absurd (by simp [Fifo.isEmpty, e]) hb
            | cons w l => exact ⟨w, l, rfl⟩
          simp only at htx
          have ha : tx.isEmpty = false := by simp [Fifo.isEmpty, htx, hl]
          have hp1 : tx.peek = b.tx.peek := by simp [Fifo.peek, htx, hl]
          rw [ite_eq_right (by rw [ha]; decide), ite_eq_right hb, hp1]
          refine ⟨⟨⟨rfl, ?_, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          show tx.data.tail = b.tx.data.tail ++ more
          rw [htx, hl]; rfl
  | mov dst mop src =>
      simp only [plain, Bool.and_eq_true, decide_eq_true_eq] at hp
      cases src with
      | status => exact absurd rfl hp.2
      | _ =>
        cases dst with
        | exec => exact absurd rfl hp.1
        | _ => exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | irq res clear wait idx =>
      simp only [execOp, execIrq]
      split
      · exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · split
        · split
          · split <;> exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        · exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | set dst v => cases dst <;> exact ⟨⟨⟨rfl, htx, hrx⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **One execution cycle.** If the machine `a` follows `b`, it still does after the cycle, and both
do the same to the pins and flags. For that `b` must not wait for a word while there are more of
them for `a`, and neither of the two may wait for room in the RX FIFO. -/
theorem tick_follows {cfg : SMConfig} (hap : cfg.shift.autopull = false) (k : Nat) (env : SMEnv) (sh : Shared) {more early gone : List Word}
    {a b : SMState} (h : Follows more early gone a b) (he : b.execPending = none) (hh : b.hostExec = false)
    (hp : plain (decode (env.imem b.pc)).op = true)
    (h1 : more = [] ∨ (SM.tick cfg k env sh b).1.txStall = false) (h2 : (SM.tick cfg k env sh b).1.rxStall = false)
    (h3 : (SM.tick cfg k env sh a).1.rxStall = false) :
    Follows more early gone (SM.tick cfg k env sh a).1 (SM.tick cfg k env sh b).1 ∧ (SM.tick cfg k env sh a).2 = (SM.tick cfg k env sh b).2 ∧
      (SM.tick cfg k env sh b).1.execPending = none ∧ (SM.tick cfg k env sh b).1.hostExec = false := by
  have e1 : a.delay = b.delay := by rw [h.same]
  have e2 : a.hostExec = b.hostExec := by rw [h.same]
  have e3 : a.execPending = b.execPending := by rw [h.same]
  have e4 : a.pc = b.pc := by rw [h.same]
  have ref : ∀ s : SMState, autopullRefill cfg s = s := fun s => by simp [autopullRefill, hap]
  have hw : ∀ s : SMState, s.execPending = none → s.currentWord env = env.imem s.pc := fun s hs => by simp [SMState.currentWord, hs]
  by_cases hd : b.delay > 0 ∧ ¬ b.hostExec = true
  · have t1 : ∀ s : SMState, (s.delay > 0 ∧ ¬ s.hostExec = true) → SM.tick cfg k env sh s = ({ s with delay := s.delay - 1 }, sh) := fun s hs => by
      unfold SM.tick; rw [ite_eq_left hs]
    rw [t1 b hd, t1 a (by rw [e1, e2]; exact hd)]
    refine ⟨⟨?_, h.tx, h.rx⟩, rfl, he, hh⟩
    show ({ a with delay := a.delay - 1 } : SMState) = _
    rw [e1]
    conv => lhs; rw [h.same]
  · have hd' : ¬ (a.delay > 0 ∧ ¬ a.hostExec = true) := by rw [e1, e2]; exact hd
    simp only [SM.tick, hd, hd', ite_false, ref, ite_self, hw b he, hw a (e3.trans he), e4] at h1 h2 h3 ⊢
    generalize (decode (env.imem b.pc)).op = op at hp h1 h2 h3 ⊢
    generalize splitDs cfg (decode (env.imem b.pc)).ds = split at h1 h2 h3 ⊢
    have g1 : more = [] ∨ (execOp cfg k env sh b op).s.txStall = false := h1.imp_right fun h => by split at h <;> exact h
    have g2 : (execOp cfg k env sh b op).s.rxStall = false := by split at h2 <;> exact h2
    have g3 : (execOp cfg k env sh a op).s.rxStall = false := by split at h3 <;> exact h3
    obtain ⟨⟨⟨r1, r2, r3⟩, r4, r5, r6, r7, r8⟩, r9, r10⟩ := execOp_follows hap k env sh h hp g1 g2 g3
    simp only [r5, r4, r6, r7, r8, e2, e3, he, hh]
    split
    · refine ⟨⟨?_, r2, r3⟩, rfl, r9.trans he, r10.trans hh⟩
      show ({ (execOp cfg k env sh a op).s with stalled := true } : SMState) = _
      conv => lhs; rw [r1]
    · refine ⟨⟨?_, r2, r3⟩, rfl, rfl, rfl⟩
      conv => lhs; rw [r1]

/-- Between the machine `s` and the machine `r` no debug flag was cleared, only the two for waiting
may have been set, and no instruction of the host came. -/
structure Kept (s r : SMState) : Prop where
  over : r.txOver = s.txOver
  under : r.rxUnder = s.rxUnder
  rxStall : s.rxStall = true → r.rxStall = true
  txStall : s.txStall = true → r.txStall = true
  host : s.hostExec = false → r.hostExec = false

/-- A machine that nothing has happened to is `Kept`. -/
theorem Kept.refl (s : SMState) : Kept s s := ⟨rfl, rfl, id, id, id⟩

/-- After a step that leaves the flags alone, the machine is still `Kept`. -/
theorem Kept.to {s r r' : SMState} (h : Kept s r) (h1 : r'.txOver = r.txOver) (h2 : r'.rxUnder = r.rxUnder) (h3 : r'.rxStall = r.rxStall)
    (h4 : r'.txStall = r.txStall) (h5 : r.hostExec = false → r'.hostExec = false) : Kept s r' :=
  ⟨h1.trans h.over, h2.trans h.under, fun e => h3.trans (h.rxStall e), fun e => h4.trans (h.txStall e), fun e => h5 (h.host e)⟩

/-- If a machine is `Kept` in one stretch of clocks and in the next one, it's `Kept` in both
together. -/
theorem Kept.trans {s r r' : SMState} (h : Kept s r) (h' : Kept r r') : Kept s r' :=
  ⟨h'.over.trans h.over, h'.under.trans h.under, fun e => h'.rxStall (h.rxStall e), fun e => h'.txStall (h.txStall e), fun e => h'.host (h.host e)⟩

/-- `Kept` for an `if`, when it holds in both cases. -/
theorem Kept.ite {s : SMState} {c : Prop} [Decidable c] {x y : SMState × Shared} (hx : Kept s x.1) (hy : Kept s y.1) : Kept s (if c then x else y).1 := by
  split
  · exact hx
  · exact hy

/-- No instruction clears a flag. -/
theorem execOp_kept (cfg : SMConfig) (k : Nat) (env : SMEnv) (sh : Shared) (s : SMState) (op : Op) : Kept s (execOp cfg k env sh s op).s := by
  cases op with
  | jmp c t => cases c <;> exact ⟨rfl, rfl, id, id, id⟩
  | wait pol src idx =>
      cases src with
      | irq => simp only [execOp, execWait]; repeat' split
               all_goals exact ⟨rfl, rfl, id, id, id⟩
      | _ => exact ⟨rfl, rfl, id, id, id⟩
  | in_ src n =>
      simp only [execOp, execIn]; repeat' split
      all_goals first | exact ⟨rfl, rfl, id, id, id⟩ | exact ⟨rfl, rfl, fun _ => rfl, id, id⟩
  | out dst n =>
      simp only [execOp, execOut]; split
      · exact ⟨rfl, rfl, id, fun _ => rfl, id⟩
      · cases dst <;> exact ⟨rfl, rfl, id, id, id⟩
  | push ifFull block res =>
      simp only [execOp, execPush]; repeat' split
      all_goals first | exact ⟨rfl, rfl, id, id, id⟩ | exact ⟨rfl, rfl, fun _ => rfl, id, id⟩
  | pull ifEmpty block res =>
      simp only [execOp, execPull]; repeat' split
      all_goals first | exact ⟨rfl, rfl, id, id, id⟩ | exact ⟨rfl, rfl, id, fun _ => rfl, id⟩
  | mov dst mop src => cases dst <;> exact ⟨rfl, rfl, id, id, id⟩
  | irq res clear wait idx => simp only [execOp, execIrq]; repeat' split
                              all_goals exact ⟨rfl, rfl, id, id, id⟩
  | set dst v => cases dst <;> exact ⟨rfl, rfl, id, id, id⟩

/-- No cycle clears a flag. -/
theorem tick_kept (cfg : SMConfig) (k : Nat) (env : SMEnv) (sh : Shared) (s : SMState) : Kept s (SM.tick cfg k env sh s).1 := by
  have h : ∀ (c : Bool) (op : Op), Kept s (execOp cfg k env sh (if c then s else autopullRefill cfg s) op).s := fun c op => by
    refine Kept.trans ?_ (execOp_kept cfg k env sh _ op)
    split
    · exact ⟨rfl, rfl, id, id, id⟩
    · unfold autopullRefill; split <;> exact ⟨rfl, rfl, id, id, id⟩
  unfold SM.tick
  refine Kept.ite ⟨rfl, rfl, id, id, id⟩ ?_
  exact Kept.ite ((h _ _).to rfl rfl rfl rfl id) ((h _ _).to rfl rfl rfl rfl fun _ => rfl)

/-! ## One clock of a chip with one machine on -/

/-- The chip `F` with another machine `m`, other pin registers and flags, and other levels in its
synchronizer. -/
def like (F : ChipState) (m : Fin 3) (s : SMState) (sh : Shared) (s1 s2 : BitVec 20) : ChipState :=
  { F.setSM m s with shared := sh, sync1 := s1, sync2 := s2 }

/-- Machine `m` is on, and the others are off. -/
structure Solo (F : ChipState) (m : Fin 3) : Prop where
  size : F.sms.size = 3
  on : F.enabled.getLsbD m = true
  off : ∀ i : Fin 3, i ≠ m → ((F.sm i).hostExec || F.enabled.getLsbD i) = false

/-- What the host may do beside machine `m` in a clock: write a word for it, read its RX FIFO, or
read a register that this does not change. -/
def fair (m : Fin 3) : Option HostOp → Bool
  | some (.write a _) => decide (a = Reg.txf m)
  | some (.read a) => decide (a = Reg.rxf m) || !(decide (0x14 ≤ a.toNat) && decide (a.toNat < 0x18))
  | none => true

/-- The machine after the read of the host in this clock. -/
def afterRead (m : Fin 3) (s : SMState) : Option HostOp → SMState
  | some (.read a) => if a = Reg.rxf m then (if s.rx.isEmpty then { s with rxUnder := true } else { s with rx := s.rx.drop }) else s
  | _ => s

/-- The machine after the write of the host in this clock. -/
def afterWrite (s : SMState) : Option HostOp → SMState
  | some (.write _ v) => if s.tx.isFull then { s with txOver := true } else { s with tx := s.tx.push v }
  | _ => s

/-- What machine `m` sees of the pins. -/
def viewOf (F : ChipState) (sh : Shared) (s2 : BitVec 20) : Word := (like F 0 {} sh 0 s2).pinsView

/-- The machine and the shared state after the clock, before the write of the host. -/
def spin (F : ChipState) (m : Fin 3) (view : Word) (sh : Shared) (s : SMState) : SMState × Shared :=
  let r := if s.divCount = 0 then SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s else (s, sh)
  ({ r.1 with divCount := if r.1.divCount = 0 then (F.cfg m).div - 1 else r.1.divCount - 1 }, r.2)

/-- In `like`, machine `m` is `s`, and the others are those of `F`. -/
theorem sm_like {F : ChipState} {m : Fin 3} (h : F.sms.size = 3) (s : SMState) (sh : Shared) (s1 s2 : BitVec 20) (i : Fin 3) :
    (like F m s sh s1 s2).sm i = if m = i then s else F.sm i := by
  show (F.setSM m s).sm i = _
  rw [Rtl.Chip.sm_setSM, h]
  simp only [m.isLt, and_true, Fin.val_inj]

/-- If the chip is changed twice, the second change counts. -/
theorem like_like {F : ChipState} {m : Fin 3} (s s' : SMState) (sh sh' : Shared) (s1 s2 t1 t2 : BitVec 20) :
    like (like F m s sh s1 s2) m s' sh' t1 t2 = like F m s' sh' t1 t2 := by
  simp only [like, ChipState.setSM, Array.setIfInBounds_setIfInBounds]

/-- Machine `m` is still the only one that is on. -/
theorem Solo.like {F : ChipState} {m : Fin 3} (h : Solo F m) (s : SMState) (sh : Shared) (s1 s2 : BitVec 20) : Solo (like F m s sh s1 s2) m where
  size := by simp [Wave.like, ChipState.setSM, h.size]
  on := h.on
  off := fun i hi => by rw [sm_like h.size, ite_eq_right (Ne.symm hi)]; exact h.off i hi

/-- If the other machines are off, a clock of all machines is `spin`, the clock of the one that is
on. -/
theorem steps_solo {F : ChipState} {m : Fin 3} (h : Solo F m) (s : SMState) (sh : Shared) (s1 s2 : BitVec 20) (view : Word) (hs : s.hostExec = false) :
    (List.range numSM).foldl (fun st i => st.stepSM view i) (like F m s sh s1 s2) =
      like F m (spin F m view sh s).1 (spin F m view sh s).2 s1 s2 := by
  have on : ∀ st, st = Wave.like F m s sh s1 s2 → st.stepSM view m = Wave.like F m (spin F m view sh s).1 (spin F m view sh s).2 s1 s2 := by
    rintro _ rfl
    have e1 : (Wave.like F m s sh s1 s2).sm m = s := by rw [sm_like h.size, ite_eq_left rfl]
    have e2 : (Wave.like F m s sh s1 s2).enabled.getLsbD m = true := h.on
    simp only [ChipState.stepSM, e1, e2, hs, Bool.false_or, Bool.true_and, decide_eq_true_eq, ite_true]
    show Wave.like (Wave.like F m s sh s1 s2) m _ _ s1 s2 = _
    rw [like_like]
    rfl
  have off : ∀ i, i < 3 → i ≠ m.val → ∀ s sh, (Wave.like F m s sh s1 s2).stepSM view i = Wave.like F m s sh s1 s2 := fun i hi hn s sh =>
    stepSM_off _ _ i (by rw [(h.like s sh s1 s2).size]; exact hi) ((h.like s sh s1 s2).off ⟨i, hi⟩ fun e => hn (congrArg Fin.val e))
  rw [show List.range numSM = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  obtain hm | hm | hm : m.val = 0 ∨ m.val = 1 ∨ m.val = 2 := by omega
  · rw [← hm, on _ rfl, off 1 (by omega) (by omega), off 2 (by omega) (by omega)]
  · rw [off 0 (by omega) (by omega), ← hm, on _ rfl, off 2 (by omega) (by omega)]
  · rw [off 0 (by omega) (by omega), off 1 (by omega) (by omega), ← hm, on _ rfl]

/-- A read of the host changes nothing but the RX FIFO of machine `m`, if it is one of those that
`fair` allows. -/
theorem hostRead_like {F : ChipState} {m : Fin 3} (h : F.sms.size = 3) (s : SMState) (sh : Shared) (s1 s2 : BitVec 20) {a : BitVec 7}
    (ha : fair m (some (.read a)) = true) :
    ((like F m s sh s1 s2).hostRead a).2 = like F m (afterRead m s (some (.read a))) sh s1 s2 := by
  have e1 : (Wave.like F m s sh s1 s2).sm m = s := by rw [sm_like h, ite_eq_left rfl]
  simp only [fair, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
  by_cases hr : a = Reg.rxf m
  · subst hr
    have h1 : ∀ s', (Wave.like F m s sh s1 s2).setSM m s' = Wave.like F m s' sh s1 s2 := fun s' => like_like s s' sh sh s1 s2 s1 s2
    rw [Rtl.Chip.hostRead_rxf _ _ m.isLt, e1, h1, h1]
    simp only [afterRead, ite_true]
    split <;> rfl
  · simp only [afterRead, hr, ite_false]
    have h2 : ¬ (a.toNat ≥ 0x14 ∧ a.toNat < 0x18) := fun h2 => (ha.resolve_left hr).elim (fun h => h h2.1) fun h => h h2.2
    have key : ∀ (c : Prop) [Decidable c] (v : Word) (st : ChipState) (r : Word × ChipState), r.2 = st → (if c then (v, st) else r).2 = st :=
      fun c _ v st r h => by split <;> first | rfl | exact h
    unfold ChipState.hostRead
    rw [ite_eq_right h2]
    repeat refine key _ _ _ _ ?_
    split <;> rfl

/-- **One clock.** What a chip does on which only machine `m` is on. -/
theorem step_like {F : ChipState} {m : Fin 3} (h : Solo F m) {s : SMState} (sh : Shared) (s1 s2 p : BitVec 20) (hs : s.hostExec = false)
    {op : Option HostOp} (ho : fair m op = true) :
    ((like F m s sh s1 s2).step p op).1 =
      like F m (afterWrite (spin F m (viewOf F sh s2) sh (afterRead m s op)).1 op) (spin F m (viewOf F sh s2) sh (afterRead m s op)).2 p s1 := by
  have hr : (afterRead m s op).hostExec = false := by
    cases op with
    | none => exact hs
    | some op =>
      cases op with
      | write a v => exact hs
      | read a =>
          simp only [afterRead]
          split
          · split <;> exact hs
          · exact hs
  have hv : ∀ s, (Wave.like F m s sh s1 s2).pinsView = viewOf F sh s2 := fun _ => rfl
  -- the synchronizer moves on at the end of the clock
  let shift := fun st : ChipState => ({ st with sync2 := st.sync1, sync1 := p } : ChipState)
  let run := fun (view : Word) (st : ChipState) => (List.range numSM).foldl (fun st i => st.stepSM view i) st
  cases op with
  | none =>
      show shift (run (Wave.like F m s sh s1 s2).pinsView (Wave.like F m s sh s1 s2)) = _
      simp only [run]
      rw [hv, steps_solo h s sh s1 s2 _ hs]; rfl
  | some op =>
      cases op with
      | read a =>
          show shift (run ((Wave.like F m s sh s1 s2).hostRead a).2.pinsView ((Wave.like F m s sh s1 s2).hostRead a).2) = _
          simp only [run]
          rw [hostRead_like h.size s sh s1 s2 ho, hv, steps_solo h _ sh s1 s2 _ hr]; rfl
      | write a v =>
          obtain rfl : a = Reg.txf m := by simpa [fair] using ho
          show shift ((run (Wave.like F m s sh s1 s2).pinsView (Wave.like F m s sh s1 s2)).hostWrite (Reg.txf m) v) = _
          simp only [run]
          rw [hv, steps_solo h s sh s1 s2 _ hs]
          have h1 := push_eq (Wave.like F m (spin F m (viewOf F sh s2) sh s).1 (spin F m (viewOf F sh s2) sh s).2 s1 s2) m v
          rw [sm_like h.size, ite_eq_left rfl] at h1
          have h2 : ∀ s' s sh, (Wave.like F m s sh s1 s2).setSM m s' = Wave.like F m s' sh s1 s2 := fun s' s sh => like_like s s' sh sh s1 s2 s1 s2
          rw [h2, h2] at h1
          have key : ∀ (c : Prop) [Decidable c] (x y : SMState) (sh : Shared), (if c then Wave.like F m x sh s1 s2 else Wave.like F m y sh s1 s2) =
              Wave.like F m (if c then x else y) sh s1 s2 := fun c _ x y sh => by split <;> rfl
          rw [key] at h1
          exact congrArg shift h1

/-! ## What the host does to the FIFOs -/

/-- The word that the host writes in this clock. -/
def put : Option HostOp → List Word
  | some (.write _ v) => [v]
  | _ => []

/-- The word that the host takes from the RX FIFO of machine `m` in this clock. -/
def took (m : Fin 3) (s : SMState) : Option HostOp → List Word
  | some (.read a) => if a = Reg.rxf m then [s.rx.peek] else []
  | _ => []

/-- No word was lost, none was read that was not there, and the machine did not have to wait for
room. -/
structure Clean (s : SMState) : Prop where
  over : s.txOver = false
  under : s.rxUnder = false
  stall : s.rxStall = false

/-- No clock clears a flag. -/
theorem spin_kept (F : ChipState) (m : Fin 3) (view : Word) (sh : Shared) (s : SMState) : Kept s (spin F m view sh s).1 := by
  simp only [spin]
  split
  · exact (tick_kept _ _ _ _ _).to rfl rfl rfl rfl id
  · exact ⟨rfl, rfl, id, id, id⟩

/-- If the flags are clear after the write of the host, they were clear before, and the word is in
the TX FIFO. -/
theorem afterWrite_clean {s : SMState} {op : Option HostOp} (h : Clean (afterWrite s op)) : Clean s ∧ (afterWrite s op).tx.data = s.tx.data ++ put op ∧
    afterWrite s op = { s with tx := (afterWrite s op).tx } := by
  cases op with
  | none => exact ⟨h, (List.append_nil _).symm, rfl⟩
  | some op =>
      cases op with
      | read a => exact ⟨h, (List.append_nil _).symm, rfl⟩
      | write a v =>
          simp only [afterWrite] at h ⊢
          split at h
          · exact absurd h.over (by simp)
          · rename_i hf
            rw [ite_eq_right hf]
            exact ⟨⟨h.over, h.under, h.stall⟩, rfl, by first | rfl | trivial⟩

/-- If the flags are clear after the read of the host, they were clear before, and the word that the
host got was the first in the RX FIFO. -/
theorem afterRead_clean {m : Fin 3} {s : SMState} {op : Option HostOp} (h : Clean (afterRead m s op)) : Clean s ∧
    took m s op ++ (afterRead m s op).rx.data = s.rx.data ∧ afterRead m s op = { s with rx := (afterRead m s op).rx } := by
  cases op with
  | none => exact ⟨h, rfl, rfl⟩
  | some op =>
      cases op with
      | write a v => exact ⟨h, rfl, rfl⟩
      | read a =>
          simp only [afterRead, took] at h ⊢
          by_cases hr : a = Reg.rxf m
          · simp only [hr, ite_true] at h ⊢
            split at h
            · exact absurd h.under (by simp)
            · rename_i he
              rw [ite_eq_right he]
              refine ⟨⟨h.over, h.under, h.stall⟩, ?_, by first | rfl | trivial⟩
              cases e : s.rx.data with
              | nil => exact absurd (by simp [Fifo.isEmpty, e]) he
              | cons v l => simp [Fifo.peek, Fifo.drop, e]
          · simp only [hr, ite_false] at h ⊢
            exact ⟨h, rfl, by first | rfl | trivial⟩

/-- With new FIFOs the two still differ in nothing but the FIFOs and the debug flags. -/
theorem Follows.with_fifos {a b : SMState} (h : a = { b with
      tx := a.tx, rx := a.rx, stalled := a.stalled, txOver := a.txOver, rxUnder := a.rxUnder, rxStall := a.rxStall, txStall := a.txStall }) (t r : Fifo) : ({ a with tx := t, rx := r } : SMState) =
      { b with tx := t, rx := r, stalled := a.stalled, txOver := a.txOver, rxUnder := a.rxUnder, rxStall := a.rxStall, txStall := a.txStall } := by
  conv => lhs; rw [h]

/-- What the host does in a clock and what the machine does. -/
def turn (F : ChipState) (m : Fin 3) (view : Word) (sh : Shared) (op : Option HostOp) (s : SMState) : SMState × Shared :=
  (afterWrite (spin F m view sh (afterRead m s op)).1 op, (spin F m view sh (afterRead m s op)).2)

/-- A flag that is set stays set. So if the machine's flags are clear after a clock, they were clear
all through it. -/
theorem turn_clean {F : ChipState} {m : Fin 3} {view : Word} {sh : Shared} {op : Option HostOp} {s : SMState} (h : Clean (turn F m view sh op s).1) :
    Clean (spin F m view sh (afterRead m s op)).1 ∧ Clean (afterRead m s op) ∧ Clean s := by
  have h1 := (afterWrite_clean h).1
  have f := spin_kept F m view sh (afterRead m s op)
  have h2 : Clean (afterRead m s op) := ⟨f.over ▸ h1.over, f.under ▸ h1.under, by
    cases e : (afterRead m s op).rxStall with
    | false => rfl
    | true => exact absurd (f.rxStall e) (by rw [h1.stall]; decide)⟩
  exact ⟨h1, h2, (afterRead_clean h2).1⟩

/-- **One clock of both.** The machine `a`, with the host at its FIFOs, follows the machine `b`
without it. -/
theorem turn_follows {F : ChipState} {m : Fin 3} (hap : (F.cfg m).shift.autopull = false) (hp : ∀ p, plain (decode (F.imemFn p)).op = true)
    {view : Word} {sh : Shared} {op : Option HostOp} {more early gone : List Word} {a b : SMState} (h : Follows more early gone a b)
    (he : b.execPending = none) (hh : b.hostExec = false) (hc : Clean (turn F m view sh op a).1)
    (h1 : (spin F m view sh b).1.txStall = false) (h2 : (spin F m view sh b).1.rxStall = false) :
    Follows (more ++ put op) early (gone ++ took m a op) (turn F m view sh op a).1 (spin F m view sh b).1 ∧
      (turn F m view sh op a).2 = (spin F m view sh b).2 ∧ (spin F m view sh b).1.execPending = none ∧ (spin F m view sh b).1.hostExec = false := by
  obtain ⟨c1, c2, -⟩ := turn_clean hc
  obtain ⟨-, r1, r2⟩ := afterRead_clean c2
  obtain ⟨-, w1, w2⟩ := afterWrite_clean hc
  have h0 : Follows more early (gone ++ took m a op) (afterRead m a op) b := by
    refine ⟨?_, ?_, by rw [List.append_assoc, r1]; exact h.rx⟩
    · rw [r2]; exact Follows.with_fifos h.same a.tx _
    · rw [r2]; exact h.tx
  have key : Follows more early (gone ++ took m a op) (spin F m view sh (afterRead m a op)).1 (spin F m view sh b).1 ∧
      (spin F m view sh (afterRead m a op)).2 = (spin F m view sh b).2 ∧ (spin F m view sh b).1.execPending = none ∧
      (spin F m view sh b).1.hostExec = false := by
    have hd : (afterRead m a op).divCount = b.divCount := by rw [h0.same]
    simp only [spin, hd] at c1 h1 h2 ⊢
    by_cases h3 : b.divCount = 0
    · simp only [h3, ite_true] at c1 h1 h2 ⊢
      obtain ⟨⟨k1, k2, k3⟩, k4, k5, k6⟩ := tick_follows hap m ⟨view, F.imemFn⟩ sh h0 he hh (hp _) (.inr h1) h2 c1.stall
      have k7 : (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh (afterRead m a op)).1.divCount = (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh b).1.divCount := by
        rw [k1]
      refine ⟨⟨?_, k2, k3⟩, k4, k5, k6⟩
      simp only [k7]
      conv => lhs; rw [k1]
    · simp only [h3, ite_false, hd]
      refine ⟨⟨?_, h0.tx, h0.rx⟩, trivial, he, hh⟩
      conv => lhs; rw [h0.same]
  obtain ⟨⟨k1, k2, k3⟩, k4, k5, k6⟩ := key
  refine ⟨⟨?_, ?_, ?_⟩, k4, k5, k6⟩
  · show afterWrite _ op = _
    simp only [turn]
    rw [w2]
    exact Follows.with_fifos k1 _ (spin F m view sh (afterRead m a op)).1.rx
  · show (afterWrite _ op).tx.data = _
    rw [w1, k2, List.append_assoc]
  · show gone ++ took m a op ++ (afterWrite _ op).rx.data = _
    rw [w2]; exact k3

/-! ## Runs -/

/-- `A` is `F` but for machine `m`, the shared state and the synchronizer, and no instruction of the
host is waiting. -/
structure Of (F : ChipState) (m : Fin 3) (A : ChipState) : Prop where
  eq : A = like F m (A.sm m) A.shared A.sync1 A.sync2
  host : (A.sm m).hostExec = false

/-- `like` gives a chip that is `Of F m`. -/
theorem Of.like {F : ChipState} {m : Fin 3} (h : Solo F m) {s : SMState} (sh : Shared) (s1 s2 : BitVec 20) (hs : s.hostExec = false) :
    Of F m (like F m s sh s1 s2) := by
  have e : (Wave.like F m s sh s1 s2).sm m = s := by rw [sm_like h.size, ite_eq_left rfl]
  exact ⟨by rw [e]; rfl, by rw [e]; exact hs⟩

/-- One clock of a chip on which only machine `m` is on is one `turn` of that machine. -/
theorem Of.step {F : ChipState} {m : Fin 3} (hF : Solo F m) {A : ChipState} (h : Of F m A) (p : BitVec 20) {op : Option HostOp} (ho : fair m op = true) :
    Of F m (A.step p op).1 ∧ ((A.step p op).1.sm m, (A.step p op).1.shared) = turn F m A.pinsView A.shared op (A.sm m) ∧
      (A.step p op).1.sync1 = p ∧ (A.step p op).1.sync2 = A.sync1 := by
  have e := step_like hF A.shared A.sync1 A.sync2 p h.host ho
  rw [← h.eq] at e
  have hv : viewOf F A.shared A.sync2 = A.pinsView := by
    conv => rhs; rw [h.eq]
    rfl
  rw [hv] at e
  have hh : (turn F m A.pinsView A.shared op (A.sm m)).1.hostExec = false := by
    have h1 : (afterRead m (A.sm m) op).hostExec = false := by
      cases op with
      | none => exact h.host
      | some op => cases op with
        | write a v => exact h.host
        | read a =>
            simp only [afterRead]
            split
            · split <;> exact h.host
            · exact h.host
    have h2 := (spin_kept F m A.pinsView A.shared (afterRead m (A.sm m) op)).host h1
    cases op with
    | none => exact h2
    | some op => cases op with
      | read a => exact h2
      | write a v => simp only [turn, afterWrite]; split <;> exact h2
  rw [e]
  refine ⟨Of.like hF _ _ _ hh, ?_, rfl, rfl⟩
  rw [sm_like hF.size, ite_eq_left rfl]; rfl

/-- `A` is a run of `n` clocks with the operations `ops` of the host and the pads `pad`. -/
def Runs (A : Nat → ChipState) (ops : Nat → Option HostOp) (pad : Nat → ChipOut → BitVec 20) (n : Nat) : Prop :=
  ∀ j, j < n → A (j + 1) = ((A j).step (pad j (A j).outputs) (ops j)).1

/-- The words that the host writes in the `n` clocks from `e` on. -/
def sent (ops : Nat → Option HostOp) (e n : Nat) : List Word := (List.range' e n).flatMap fun t => put (ops t)

/-- The words that the host takes from the RX FIFO in the `n` clocks from `e` on. -/
def taken (m : Fin 3) (A : Nat → ChipState) (ops : Nat → Option HostOp) (e n : Nat) : List Word :=
  (List.range' e n).flatMap fun t => took m ((A t).sm m) (ops t)

/-- In one clock more the host has written the same words, and then the ones of this clock. -/
theorem sent_succ (ops : Nat → Option HostOp) (e n : Nat) : sent ops e (n + 1) = sent ops e n ++ put (ops (e + n)) := by
  simp [sent, List.range'_concat]

/-- In one clock more the host has taken the same words, and then the ones of this clock. -/
theorem taken_succ (m : Fin 3) (A : Nat → ChipState) (ops : Nat → Option HostOp) (e n : Nat) :
    taken m A ops e (n + 1) = taken m A ops e n ++ took m ((A (e + n)).sm m) (ops (e + n)) := by
  simp [taken, List.range'_concat]

/-- The words that the host writes in two stretches of clocks, one after the other. -/
theorem sent_add (ops : Nat → Option HostOp) (e a b : Nat) : sent ops e (a + b) = sent ops e a ++ sent ops (e + a) b := by
  rw [sent, ← List.range'_append_1, List.flatMap_append]; rfl

/-- The words that the host takes in two stretches of clocks, one after the other. -/
theorem taken_add (m : Fin 3) (A : Nat → ChipState) (ops : Nat → Option HostOp) (e a b : Nat) :
    taken m A ops e (a + b) = taken m A ops e a ++ taken m A ops (e + a) b := by
  rw [taken, ← List.range'_append_1, List.flatMap_append]; rfl

section Runs

variable {F : ChipState} {m : Fin 3} {A B : Nat → ChipState} {ops : Nat → Option HostOp} {pad : Nat → ChipOut → BitVec 20} {n : Nat}

/-- If the first chip of a run is `F` but for machine `m`, so are all chips of the run. -/
theorem Runs.of (hF : Solo F m) (h : Runs A ops pad n) (ho : ∀ j, j < n → fair m (ops j) = true) (h0 : Of F m (A 0)) : ∀ j, j ≤ n → Of F m (A j)
  | 0, _ => h0
  | j + 1, hj => by rw [h j hj]; exact ((h.of hF ho h0 j (by omega)).step hF _ (ho j hj)).1

/-- When the flags are clear at the end, they were clear all the time. -/
theorem Runs.clean (hF : Solo F m) (h : Runs A ops pad n) (ho : ∀ j, j < n → fair m (ops j) = true) (h0 : Of F m (A 0))
    (hc : Clean ((A n).sm m)) : ∀ i j, j + i = n → Clean ((A j).sm m)
  | 0, j, e => by obtain rfl : j = n := by omega
                  exact hc
  | i + 1, j, e => by
      have h1 := h.clean hF ho h0 hc i (j + 1) (by omega)
      rw [h j (by omega)] at h1
      have h2 := ((h.of hF ho h0 j (by omega)).step hF (pad j (A j).outputs) (ho j (by omega))).2.1
      rw [show (((A j).step (pad j (A j).outputs) (ops j)).1.sm m) = _ from congrArg Prod.fst h2] at h1
      exact (turn_clean h1).2.2

/-- In a run without a host, the machine is `Kept` from any clock to the end. -/
theorem Runs.kept (hF : Solo F m) (h : Runs B (fun _ => none) pad n) (h0 : Of F m (B 0)) : ∀ i j, j + i = n → Kept ((B j).sm m) ((B n).sm m)
  | 0, j, e => by obtain rfl : j = n := by omega
                  exact Kept.refl _
  | i + 1, j, e => by
      have h1 := h.kept hF h0 i (j + 1) (by omega)
      refine Kept.trans ?_ h1
      have h2 := ((h.of hF (fun _ _ => rfl) h0 j (by omega)).step hF (pad j (B j).outputs) (op := none) rfl).2.1
      rw [h j (by omega), show (((B j).step (pad j (B j).outputs) none).1.sm m) = _ from congrArg Prod.fst h2]
      exact spin_kept F m _ _ _

/-- **A run beside its host.** `A` starts like `B`, but more words wait for it and its RX FIFO holds
words from before. If `B` neither waits for a word nor for room and the flags of `A` are clear at
the end, then `A` does what `B` does. -/
theorem Runs.follows (hF : Solo F m) (hap : (F.cfg m).shift.autopull = false) (hp : ∀ p, plain (decode (F.imemFn p)).op = true)
    (hA : Runs A ops pad n) (hB : Runs B (fun _ => none) pad n) (ho : ∀ j, j < n → fair m (ops j) = true) (hA0 : Of F m (A 0)) (hB0 : Of F m (B 0))
    (hc : Clean ((A n).sm m)) (ht : ((B n).sm m).txStall = false) (hr : ((B n).sm m).rxStall = false) {more early gone : List Word}
    (h : Follows more early gone ((A 0).sm m) ((B 0).sm m)) (he : ((B 0).sm m).execPending = none)
    (hs : (A 0).shared = (B 0).shared ∧ (A 0).sync1 = (B 0).sync1 ∧ (A 0).sync2 = (B 0).sync2) : ∀ j, j ≤ n →
    Follows (more ++ sent ops 0 j) early (gone ++ taken m A ops 0 j) ((A j).sm m) ((B j).sm m) ∧ ((B j).sm m).execPending = none ∧
      ((A j).shared = (B j).shared ∧ (A j).sync1 = (B j).sync1 ∧ (A j).sync2 = (B j).sync2)
  | 0, _ => ⟨by simpa [sent, taken] using h, he, hs⟩
  | j + 1, hj => by
      obtain ⟨i1, i2, i3, i4, i5⟩ := Runs.follows hF hap hp hA hB ho hA0 hB0 hc ht hr h he hs j (by omega)
      have oA := hA.of hF ho hA0 j (by omega)
      have oB := hB.of hF (fun _ _ => rfl) hB0 j (by omega)
      have vA : (A j).pinsView = (B j).pinsView := by rw [oA.eq, oB.eq, i3, i5]; rfl
      have uA : (A j).outputs = (B j).outputs := by rw [oA.eq, oB.eq, i3]; rfl
      obtain ⟨-, a2, a3, a4⟩ := oA.step hF (pad j (A j).outputs) (ho j hj)
      obtain ⟨-, b2, b3, b4⟩ := oB.step hF (pad j (B j).outputs) (op := none) rfl
      have cA := hA.clean hF ho hA0 hc (n - (j + 1)) (j + 1) (by omega)
      have kB := hB.kept hF hB0 (n - (j + 1)) (j + 1) (by omega)
      have fB : ((B (j + 1)).sm m).txStall = false ∧ ((B (j + 1)).sm m).rxStall = false := by
        constructor
        · cases e : ((B (j + 1)).sm m).txStall with
          | false => rfl
          | true => exact absurd (kB.txStall e) (by rw [ht]; decide)
        · cases e : ((B (j + 1)).sm m).rxStall with
          | false => rfl
          | true => exact absurd (kB.rxStall e) (by rw [hr]; decide)
      rw [hA j hj] at cA ⊢
      rw [hB j hj] at fB ⊢
      have a1 := congrArg Prod.fst a2
      have a5 := congrArg Prod.snd a2
      have b1 := congrArg Prod.fst b2
      have b5 := congrArg Prod.snd b2
      simp only at a1 a5 b1 b5
      rw [a1] at cA
      rw [b1] at fB
      rw [vA, i3] at cA a1 a5
      obtain ⟨c1, c2, c3, c4⟩ := turn_follows hap hp i1 i2 oB.host cA fB.1 fB.2
      rw [a1, b1, a5, b5, a3, b3, a4, b4, uA, sent_succ, taken_succ, ← List.append_assoc, ← List.append_assoc, Nat.zero_add]
      exact ⟨c1, c3, c2, rfl, i4⟩

end Runs

end Wave
