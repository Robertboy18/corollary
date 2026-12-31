import Wave.Stream

/-!
# Frames without gaps

`Drawing.Repeats` is about every host, so it has two conditions that a host can break: nothing may
be lost, and a word that comes early cuts off the end of the frame before it. Here is a host that
keeps up (`KeepsUp`). Each of its words is there when the program is ready for it, and none comes
before the TX FIFO has room for it. Then both conditions are gone, for any number of frames:

* Nothing is lost (`Runs.unlost`, `Waits.unlost`).
* While the `pull` waits for a word and while its delay runs, no pin moves (`Waits.hold`). So the
  last levels of a frame stay for that long, although the next frame has begun.

So the frames follow each other without a gap, whenever their words have come. `Drawing.Again.fed`
is the theorem on the model and `Drawing.fed_on_pins` the one at the RTL pins.
`Drawing.Again.gapless` and `Drawing.gapless_on_pins` are about one such host, which sends a word
exactly every `T` clocks. `Wave.Player` applies them to programs that play any waveform.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs Rtl Rtl.Chip

/-! ## The delay of the `pull` -/

/-- The clocks that the `pull` takes at which machine `m` of the chip `F` stands, with its delay. -/
def pullClocks (F : ChipState) (m : Fin 3) : Nat := ((splitDs (F.cfg m) (decode (F.imemFn (F.sm m).pc)).ds).delay + 1) * (F.cfg m).div

/-- As long as a delay runs, or the clock divider counts, no pin moves. -/
theorem spin_delay {F : ChipState} {m : Fin 3} (hdiv : 0 < (F.cfg m).div) {s : SMState} (hs : s.hostExec = false) {n : Nat}
    (h : n < s.delay * (F.cfg m).div + s.divCount) (view : Word) (sh : Shared) :
    (spin F m view sh s).2 = sh ∧ (spin F m view sh s).1.hostExec = false ∧
      n ≤ (spin F m view sh s).1.delay * (F.cfg m).div + (spin F m view sh s).1.divCount := by
  by_cases hd : s.divCount = 0
  · obtain ⟨k, hk⟩ : ∃ k, s.delay = k + 1 := by
      cases e : s.delay with
      | zero => rw [e, hd, Nat.zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
      | succ k => exact ⟨k, rfl⟩
    have t : SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s = ({ s with delay := s.delay - 1 }, sh) := by
      unfold SM.tick
      rw [ite_eq_left ⟨by omega, by rw [hs]; decide⟩]
    have e : spin F m view sh s = ({ s with delay := s.delay - 1, divCount := (F.cfg m).div - 1 }, sh) := by
      unfold spin
      rw [ite_eq_left hd, t]
      simp only [hd, ite_true]
    rw [e]
    refine ⟨rfl, hs, ?_⟩
    show n ≤ (s.delay - 1) * (F.cfg m).div + ((F.cfg m).div - 1)
    rw [hk, hd, Nat.succ_mul] at h
    rw [hk, Nat.add_sub_cancel]
    omega
  · have e : spin F m view sh s = ({ s with divCount := s.divCount - 1 }, sh) := by
      unfold spin
      rw [ite_eq_right hd]
      simp only [hd, ite_false]
    rw [e]
    refine ⟨rfl, hs, ?_⟩
    show n ≤ s.delay * (F.cfg m).div + (s.divCount - 1)
    omega

/-- Similar machines have the same delay to go. -/
theorem Similar.waits_as {a b : SMState} (h : Similar a b) : a.hostExec = b.hostExec ∧ a.delay = b.delay := by
  unfold Similar at h
  rw [h]
  exact ⟨rfl, rfl⟩

section Hold

variable {F : ChipState} {m : Fin 3} {G : List (List Nat)} {P : Nat} (w : Waits F m G P)
include w

/-- A machine at home that finds a word moves no pin, and then the delay of its `pull` runs. The
word has left the FIFO. -/
theorem Waits.spin_full {s : SMState} {sh : Shared} (h : Home F m G P s sh) (ht : s.tx.data ≠ []) (hd : s.divCount = 0) (view : Word) :
    (spin F m view sh s).2 = sh ∧ (spin F m view sh s).1.hostExec = false ∧
      (spin F m view sh s).1.delay * (F.cfg m).div + (spin F m view sh s).1.divCount + 1 = pullClocks F m ∧ (spin F m view sh s).1.tx.data = s.tx.data.tail := by
  obtain ⟨a1, a2, a3, a4⟩ := w.at_pull h
  obtain ⟨β, h1, h2⟩ := h
  have hs := w.side β
  rw [← h2] at hs
  obtain ⟨r, hr⟩ := isPull_spec w.pull
  have hw : s.currentWord ⟨view, F.imemFn⟩ = F.imemFn (F.sm m).pc := by simp only [SMState.currentWord, a2, a3]
  have he : ¬ s.tx.isEmpty = true := by simpa [Fifo.isEmpty] using ht
  have e : Corollary.execOp (F.cfg m) m ⟨view, F.imemFn⟩ sh s (.pull false true r) =
      { s := { s with osr := s.tx.peek, osrCnt := 0, tx := s.tx.drop }, sh := sh } := by
    simp only [Corollary.execOp, Corollary.execPull, w.autopull, Bool.false_eq_true, or_self, false_and, ite_false]
    rw [ite_eq_right he]
  have t : (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s).2 = sh ∧ (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s).1.hostExec = false ∧
      (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s).1.delay = (splitDs (F.cfg m) (decode (F.imemFn (F.sm m).pc)).ds).delay ∧
      (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s).1.divCount = 0 ∧ (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s).1.tx.data = s.tx.data.tail := by
    unfold SM.tick
    rw [ite_eq_right a1, hw]
    simp only [hr, ite_true, e, hs, a4, Bool.false_eq_true, ite_false, Option.isSome_none, or_self]
    exact ⟨trivial, trivial, trivial, hd, rfl⟩
  obtain ⟨t1, t2, t3, t4, t5⟩ := t
  have e' : spin F m view sh s = ({ (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s).1 with divCount := (F.cfg m).div - 1 },
      (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s).2) := by
    unfold spin
    rw [ite_eq_left hd]
    simp only [t4, ite_true]
  rw [e']
  refine ⟨t1, t2, ?_, t5⟩
  show (SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s).1.delay * (F.cfg m).div + ((F.cfg m).div - 1) + 1 = _
  rw [t3, pullClocks, Nat.succ_mul]
  have := w.div
  omega

/-- The machine waits for its word, or it has it and the delay of its `pull` runs for `n` more
clocks. -/
def Holding (F : ChipState) (m : Fin 3) (G : List (List Nat)) (P n : Nat) (s : SMState) (sh : Shared) : Prop :=
  Home F m G P s sh ∨ s.hostExec = false ∧ n ≤ s.delay * (F.cfg m).div + s.divCount

/-- A machine that is `Holding` moves no pin, whatever the host does to the FIFOs. -/
theorem Waits.turn_holding {s : SMState} {sh : Shared} {n : Nat} (h : Holding F m G P (n + 1) s sh) (hn : n < pullClocks F m) (view : Word) (op : Option HostOp) :
    (turn F m view sh op s).2 = sh ∧ Holding F m G P n (turn F m view sh op s).1 sh := by
  obtain ⟨r1, r2⟩ := afterRead_same m s op
  -- what the host does to the FIFOs does not count
  obtain ⟨r3, r4⟩ := (Similar.read m s op).waits_as
  have keep : ∀ t : SMState, (t.hostExec = false ∧ n ≤ t.delay * (F.cfg m).div + t.divCount) →
      Holding F m G P n (afterWrite t op) sh := fun t ht => by
    obtain ⟨e1, e2⟩ := (Similar.write t op).waits_as
    exact .inr ⟨e1.trans ht.1, by rw [e2, afterWrite_same]; exact ht.2⟩
  rcases h with h | ⟨h1, h2⟩
  · by_cases h0 : s.divCount = 0 ∧ s.tx.data ≠ []
    · have h1 : Home F m G P (afterRead m s op) sh := by
        obtain ⟨β, h1, h2⟩ := h
        exact ⟨β, (Similar.read m s op).trans h1, h2⟩
      obtain ⟨k1, k2, k3, -⟩ := w.spin_full h1 (by rw [r1]; exact h0.2) (r2.trans h0.1) view
      exact ⟨k1, keep _ ⟨k2, by omega⟩⟩
    · obtain ⟨k1, k2, -⟩ := h.rest w (fun hd => Classical.byContradiction fun ht => h0 ⟨hd, ht⟩) view op
      exact ⟨k2, .inl k1⟩
  · obtain ⟨k1, k2, k3⟩ := spin_delay w.div (r3.trans h1) (n := n) (by rw [r4, r2]; omega) view sh
    exact ⟨k1, keep _ ⟨k2, k3⟩⟩

/-- **The pins stay while the `pull` waits and while its delay runs.** The machine is at home in
clock `e`. Then the pins are the same for `pullClocks` more clocks, whether there is a word, comes
one or comes none, and whatever else the host does to the FIFOs. -/
theorem Waits.hold {A : Nat → ChipState} {ops : Nat → Option HostOp} {pad : Nat → ChipOut → BitVec 20} {e n : Nat}
    (hA : Runs (fun j => A (e + j)) (fun j => ops (e + j)) pad n) (ho : ∀ j, j < n → fair m (ops (e + j)) = true) (h0 : Of F m (A e))
    (hh : Home F m G P ((A e).sm m) (A e).shared) {j : Nat} (hj : j ≤ n) (hk : j ≤ pullClocks F m) : (A (e + j)).shared = (A e).shared := by
  have key : ∀ j, j ≤ n → j ≤ pullClocks F m → (A (e + j)).shared = (A e).shared ∧
      Holding F m G P (pullClocks F m - j) ((A (e + j)).sm m) (A (e + j)).shared := by
    intro j
    induction j with
    | zero => intro _ _; exact ⟨rfl, .inl hh⟩
    | succ j ih =>
        intro hj hk
        obtain ⟨i1, i2⟩ := ih (by omega) (by omega)
        have o : Of F m (A (e + j)) := hA.of w.solo ho h0 j (by omega)
        obtain ⟨-, t1, -, -⟩ := o.step w.solo (pad j (A (e + j)).outputs) (ho j hj)
        have e1 : A (e + (j + 1)) = ((A (e + j)).step (pad j (A (e + j)).outputs) (ops (e + j))).1 := hA j hj
        have t2 := congrArg Prod.fst t1
        have t3 := congrArg Prod.snd t1
        simp only at t2 t3
        rw [show pullClocks F m - j = pullClocks F m - (j + 1) + 1 by omega] at i2
        obtain ⟨r1, r2⟩ := w.turn_holding i2 (by omega) (A (e + j)).pinsView (ops (e + j))
        rw [e1, t2, t3, r1]
        exact ⟨i1, r2⟩
  exact (key j hj hk).1

end Hold

/-! ## Nothing is lost -/

/-- The instruction puts no word into the RX FIFO. -/
def mute (cfg : SMConfig) : Op → Bool
  | .push .. => false
  | .in_ .. => !cfg.shift.autopush
  | _ => true

/-- An instruction that is `mute` never waits for room in the RX FIFO, and the TX FIFO doesn't get
longer. -/
theorem execOp_mute {cfg : SMConfig} (hap : cfg.shift.autopull = false) (k : Nat) (env : SMEnv) (sh : Shared) (s : SMState) {op : Op} (hp : plain op = true)
    (hm : mute cfg op = true) : (Corollary.execOp cfg k env sh s op).s.rxStall = s.rxStall ∧
      (Corollary.execOp cfg k env sh s op).s.tx.data.length ≤ s.tx.data.length ∧ (Corollary.execOp cfg k env sh s op).s.execPending = s.execPending ∧
      (Corollary.execOp cfg k env sh s op).execNext = none := by
  cases op with
  | jmp c t => cases c <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | wait pol src idx =>
      cases src with
      | irq =>
          simp only [Corollary.execOp, Corollary.execWait]
          repeat' split
          all_goals exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
      | _ => exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | in_ src n =>
      have ha : cfg.shift.autopush = false := by simpa [mute] using hm
      simp only [Corollary.execOp, Corollary.execIn, ha, Bool.false_eq_true, false_and, ite_false]
      exact ⟨trivial, Nat.le_refl _, trivial, trivial⟩
  | out dst n =>
      simp only [Corollary.execOp, Corollary.execOut, hap, Bool.false_eq_true, false_and, ite_false]
      cases dst with
      | exec => exact absurd hp (by simp [plain])
      | _ => exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | push ifFull block res => exact absurd hm (by simp [mute])
  | pull ifEmpty block res =>
      simp only [Corollary.execOp, Corollary.execPull]
      repeat' split
      all_goals first
        | exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
        | exact ⟨rfl, by simp only [Fifo.drop, List.length_tail]; omega, rfl, rfl⟩
  | mov dst mop src =>
      cases dst with
      | exec => exact absurd hp (by simp [plain])
      | _ => exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | irq res clear wait idx =>
      simp only [Corollary.execOp, Corollary.execIrq]
      repeat' split
      all_goals exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  | set dst v => cases dst <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl⟩

/-- A cycle with a `mute` instruction never waits for room, takes words from the TX FIFO only, and
leaves no other instruction to run. -/
theorem tick_mute {cfg : SMConfig} (hap : cfg.shift.autopull = false) (k : Nat) (env : SMEnv) (sh : Shared) {s : SMState} (he : s.execPending = none)
    (hp : plain (decode (env.imem s.pc)).op = true) (hm : mute cfg (decode (env.imem s.pc)).op = true) :
    (SM.tick cfg k env sh s).1.rxStall = s.rxStall ∧ (SM.tick cfg k env sh s).1.tx.data.length ≤ s.tx.data.length ∧
      (SM.tick cfg k env sh s).1.execPending = none := by
  have ref : ∀ s : SMState, autopullRefill cfg s = s := fun s => by simp [autopullRefill, hap]
  have hw : s.currentWord env = env.imem s.pc := by simp [SMState.currentWord, he]
  obtain ⟨e1, e2, e3, e4⟩ := execOp_mute hap k env sh s hp hm
  by_cases hd : s.delay > 0 ∧ ¬ s.hostExec = true
  · have t : SM.tick cfg k env sh s = ({ s with delay := s.delay - 1 }, sh) := by unfold SM.tick; rw [ite_eq_left hd]
    rw [t]
    exact ⟨rfl, Nat.le_refl _, he⟩
  · simp only [SM.tick, hd, ite_false, ref, ite_self, hw]
    split
    · exact ⟨e1, e2, e3.trans he⟩
    · exact ⟨e1, e2, e4⟩

/-- One clock in which the machine leaves room for the word of the host, who takes nothing from the
RX FIFO. -/
theorem turn_room {F : ChipState} {m : Fin 3} (hap : (F.cfg m).shift.autopull = false) (hp : ∀ p, plain (decode (F.imemFn p)).op = true)
    (hm : ∀ p, mute (F.cfg m) (decode (F.imemFn p)).op = true) (view : Word) (sh : Shared) {op : Option HostOp} {s : SMState} (hr : took m s op = [])
    (he : s.execPending = none) (hc : Clean s) (hl : (spin F m view sh s).1.tx.data.length + (put op).length ≤ fifoDepth) :
    Clean (turn F m view sh op s).1 ∧ (turn F m view sh op s).1.tx.data.length = (spin F m view sh s).1.tx.data.length + (put op).length ∧
      (turn F m view sh op s).1.execPending = none ∧ (spin F m view sh s).1.tx.data.length ≤ s.tx.data.length := by
  have h1 : afterRead m s op = s := by
    cases op with
    | none => rfl
    | some op => cases op with
      | write a v => rfl
      | read a =>
          have ha : a ≠ Reg.rxf m := fun ha => by simp [took, ha] at hr
          simp only [afterRead, ha, ite_false]
  have k := spin_kept F m view sh s
  have key : (spin F m view sh s).1.rxStall = s.rxStall ∧ (spin F m view sh s).1.tx.data.length ≤ s.tx.data.length ∧
      (spin F m view sh s).1.execPending = none := by
    unfold spin
    by_cases hd : s.divCount = 0
    · rw [ite_eq_left hd]
      exact tick_mute hap m ⟨view, F.imemFn⟩ sh he (hp _) (hm _)
    · rw [ite_eq_right hd]
      exact ⟨rfl, Nat.le_refl _, he⟩
  have c : Clean (spin F m view sh s).1 := ⟨k.over.trans hc.over, k.under.trans hc.under, key.1.trans hc.stall⟩
  unfold turn
  rw [h1]
  cases op with
  | none => exact ⟨c, rfl, key.2.2, key.2.1⟩
  | some op => cases op with
    | read a => exact ⟨c, rfl, key.2.2, key.2.1⟩
    | write a v =>
        have hl : (spin F m view sh s).1.tx.data.length + 1 ≤ fifoDepth := hl
        have hf : ¬ (spin F m view sh s).1.tx.isFull = true := by
          simp only [Fifo.isFull, decide_eq_true_eq]
          omega
        simp only [afterWrite]
        rw [ite_eq_right hf]
        refine ⟨⟨c.over, c.under, c.stall⟩, ?_, key.2.2, key.2.1⟩
        show ((spin F m view sh s).1.tx.data ++ [v]).length = (spin F m view sh s).1.tx.data.length + 1
        rw [List.length_append]
        rfl

/-- One clock in which there is room for the word of the host, whatever the machine does. -/
theorem turn_unlost {F : ChipState} {m : Fin 3} (hap : (F.cfg m).shift.autopull = false) (hp : ∀ p, plain (decode (F.imemFn p)).op = true)
    (hm : ∀ p, mute (F.cfg m) (decode (F.imemFn p)).op = true) (view : Word) (sh : Shared) {op : Option HostOp} {s : SMState} (hr : took m s op = [])
    (he : s.execPending = none) (hc : Clean s) (hl : s.tx.data.length + (put op).length ≤ fifoDepth) :
    Clean (turn F m view sh op s).1 ∧ (turn F m view sh op s).1.tx.data.length ≤ s.tx.data.length + (put op).length ∧
      (turn F m view sh op s).1.execPending = none := by
  have h1 : (spin F m view sh s).1.tx.data.length ≤ s.tx.data.length := by
    unfold spin
    split
    · exact (tick_mute hap m ⟨view, F.imemFn⟩ sh he (hp _) (hm _)).2.1
    · exact Nat.le_refl _
  obtain ⟨r1, r2, r3, -⟩ := turn_room hap hp hm view sh hr he hc (by omega)
  exact ⟨r1, by omega, r3⟩

/-- **Nothing is lost while there is room.** The program puts nothing into the RX FIFO, the host
takes nothing from it, and the words that wait in the beginning and those that come are no more than
the TX FIFO has places. -/
theorem Runs.unlost {F : ChipState} {m : Fin 3} (hF : Solo F m) (hap : (F.cfg m).shift.autopull = false) (hp : ∀ p, plain (decode (F.imemFn p)).op = true)
    (hm : ∀ p, mute (F.cfg m) (decode (F.imemFn p)).op = true) {A : Nat → ChipState} {ops : Nat → Option HostOp} {pad : Nat → ChipOut → BitVec 20} {n : Nat}
    (h : Runs A ops pad n) (ho : ∀ j, j < n → fair m (ops j) = true) (hr : ∀ j, j < n → took m ((A j).sm m) (ops j) = []) (h0 : Of F m (A 0))
    (he : ((A 0).sm m).execPending = none) (hc : Clean ((A 0).sm m)) (hl : ((A 0).sm m).tx.data.length + (sent ops 0 n).length ≤ fifoDepth) : Clean ((A n).sm m) := by
  have key : ∀ j, j ≤ n → Clean ((A j).sm m) ∧ ((A j).sm m).tx.data.length ≤ ((A 0).sm m).tx.data.length + (sent ops 0 j).length ∧
      ((A j).sm m).execPending = none := by
    intro j
    induction j with
    | zero => intro _; exact ⟨hc, Nat.le_add_right _ _, he⟩
    | succ j ih =>
        intro hj
        obtain ⟨i1, i2, i3⟩ := ih (by omega)
        have o := h.of hF ho h0 j (by omega)
        obtain ⟨-, t1, -, -⟩ := o.step hF (pad j (A j).outputs) (ho j hj)
        have t2 := congrArg Prod.fst t1
        simp only at t2
        have s1 : (sent ops 0 (j + 1)).length = (sent ops 0 j).length + (put (ops j)).length := by rw [sent_succ, List.length_append, Nat.zero_add]
        have s2 : (sent ops 0 (j + 1)).length ≤ (sent ops 0 n).length := by
          obtain ⟨u, hu⟩ : ∃ u, n = j + 1 + u := ⟨n - (j + 1), by omega⟩
          rw [hu, sent_add ops 0 (j + 1) u, List.length_append]
          exact Nat.le_add_right _ _
        obtain ⟨u1, u2, u3⟩ := turn_unlost hap hp hm (A j).pinsView (A j).shared (hr j hj) i3 i1 (by omega)
        rw [h j hj, t2]
        exact ⟨u1, by omega, u3⟩
  exact (key n (Nat.le_refl n)).1

/-- **Nothing is lost when the FIFO is full and the machine takes a word.** The machine is at home
and finds a word in the first clock, so there is one place more than in `Runs.unlost`. -/
theorem Waits.unlost {F : ChipState} {m : Fin 3} {G : List (List Nat)} {P : Nat} (w : Waits F m G P) (hm : ∀ p, mute (F.cfg m) (decode (F.imemFn p)).op = true)
    {A : Nat → ChipState} {ops : Nat → Option HostOp} {pad : Nat → ChipOut → BitVec 20} {n : Nat} (h : Runs A ops pad n) (ho : ∀ j, j < n → fair m (ops j) = true)
    (hr : ∀ j, j < n → took m ((A j).sm m) (ops j) = []) (h0 : Of F m (A 0)) (hh : Home F m G P ((A 0).sm m) (A 0).shared) (hd : ((A 0).sm m).divCount = 0)
    (ht : ((A 0).sm m).tx.data ≠ []) (hc : Clean ((A 0).sm m)) (hl : ((A 0).sm m).tx.data.length + (sent ops 0 n).length ≤ fifoDepth + 1) : Clean ((A n).sm m) := by
  cases n with
  | zero => exact hc
  | succ n =>
      obtain ⟨-, t1, -, -⟩ := h0.step w.solo (pad 0 (A 0).outputs) (ho 0 (Nat.succ_pos n))
      have t2 := congrArg Prod.fst t1
      simp only at t2
      have t2 : (A 1).sm m = (turn F m (A 0).pinsView (A 0).shared (ops 0) ((A 0).sm m)).1 := (congrArg (·.sm m) (h 0 (Nat.succ_pos n))).trans t2
      have s1 : (sent ops 0 (n + 1)).length = (put (ops 0)).length + (sent ops 1 n).length := by
        rw [Nat.add_comm n 1, sent_add, List.length_append, sent_succ]; rfl
      have s2 : (spin F m (A 0).pinsView (A 0).shared ((A 0).sm m)).1.tx.data.length + 1 = ((A 0).sm m).tx.data.length := by
        rw [(w.spin_full hh ht hd (A 0).pinsView).2.2.2, List.length_tail]
        have := List.length_pos_iff.mpr ht
        omega
      obtain ⟨u1, u2, u3, -⟩ := turn_room w.autopull w.plain hm (A 0).pinsView (A 0).shared (hr 0 (Nat.succ_pos n)) (w.at_pull hh).2.1 hc (by omega)
      rw [← t2] at u1 u2 u3
      have key := Runs.unlost w.solo w.autopull w.plain hm (A := fun j => A (1 + j)) (ops := fun j => ops (1 + j)) (h.from 1 n (by omega)) (fun j _ => ho _ (by omega))
        (fun j _ => hr _ (by omega)) (h.of w.solo ho h0 1 (by omega)) u3 u1 (by rw [sent_from]; show ((A 1).sm m).tx.data.length + _ ≤ _; omega)
      rwa [Nat.add_comm n 1]

/-! ## Frames without a gap -/

/-- If the check over the whole program memory passes, every instruction in it is `mute`. -/
theorem mute_spec {F : ChipState} {m : Fin 3} (h : ((List.range 32).all fun p => mute (F.cfg m) (decode (F.imemFn (BitVec.ofNat 5 p))).op) = true) (p : BitVec 5) :
    mute (F.cfg m) (decode (F.imemFn p)).op = true := by
  have := List.all_eq_true.mp h p.toNat (List.mem_range.mpr p.isLt)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- The words `q`, which are there from the start, and those of `l` behind them, each with the clock
from which on the machine can see it. -/
def supply (q : List Word) (l : List (Nat × Word)) : List (Nat × Word) := q.map (fun v => (0, v)) ++ l

/-- **None is late, and none comes before there is room.** Frame `i` begins in clock `e + T * i`.
Word `i` is there by then, but not before frame `i - 4` has begun, because the TX FIFO has four
places. -/
def OnTime (e T : Nat) (xs : List (Nat × Word)) : Prop := ∀ i x, xs[i]? = some x → x.1 ≤ e + T * i ∧ e + T * i < x.1 + fifoDepth * T

/-- Word `i` is there in clock `t` if it has come by then, and otherwise it isn't. -/
theorem supply_split {ops : Nat → Option HostOp} {N i b : Nat} {q : List Word} {v : Word} (h : (supply q (arriving ops N))[i]? = some (b, v)) {t : Nat} (ht : t ≤ N) :
    (t < b → (q ++ sent ops 0 t).length ≤ i) ∧ (b ≤ t → (q ++ sent ops 0 t)[i]? = some v) := by
  unfold supply at h
  by_cases hi : i < q.length
  · rw [List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, List.getElem?_eq_getElem hi] at h
    have h1 := Option.some.inj h
    obtain rfl : 0 = b := congrArg Prod.fst h1
    obtain rfl : q[i] = v := congrArg Prod.snd h1
    exact ⟨fun h => absurd h (Nat.not_lt_zero t), fun _ => by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]⟩
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map] at h
    obtain ⟨s1, s2⟩ := arriving_split h ht
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have := s1 hb
      rw [List.length_append]
      omega
    · rw [List.getElem?_append_right (by omega)]
      exact s2 hb

section Frames

variable {d : Drawing} {P : Nat} {F : ChipState} {m : Fin 3} {G : List (List Nat)} {T : Nat} {f : Nat → Level}

/-- **Every host that keeps up, on the model.** The program puts nothing into the RX FIFO (`hq`).
The chip `A` starts at home with the words `q` in the TX FIFO, and for `N` clocks the host writes
words for machine `m` and takes none from it (`hr`). All these words are those of the payloads `βs`
(`hw`). The first one is there from clock `a` on, and the others come at any time, as long as none
is late and none comes before there is room for it (`OnTime`). `T`, a multiple of the clock divider,
is the clocks after which the program is back at its `pull`. Then nothing is lost, frame `i` begins
in clock `looks div 0 a + T * i`, whenever its word came, and it is as drawn for `T` clocks and for
as many more as the `pull` of the next frame takes with its delay (`pullClocks`). -/
theorem Drawing.Again.fed (h : d.Again P F m G T f []) (hq : ∀ p, mute (F.cfg m) (decode (F.imemFn p)).op = true) (hT : (F.cfg m).div ∣ T)
    {A : Nat → ChipState} {ops : Nat → Option HostOp} {sched : List (Nat × BitVec 20)} {N : Nat} (hA : Runs A ops (padOf sched) N)
    (ho : ∀ t, t < N → fair m (ops t) = true) (hr : ∀ t, t < N → took m ((A t).sm m) (ops t) = []) (h0 : Of F m (A 0)) (hh : Home F m G P ((A 0).sm m) (A 0).shared)
    (hd : ((A 0).sm m).divCount = 0) {q : List Word} (ht : ((A 0).sm m).tx.data = q) (hc : Clean ((A 0).sm m)) {βs : List (Nat → Bool)} {a : Nat}
    (hw : (supply q (arriving ops N)).map Prod.snd = βs.map fun β => wordOf β 32 f) (ha : ∀ x, (supply q (arriving ops N))[0]? = some x → x.1 = a)
    (hi : OnTime (looks (F.cfg m).div 0 a) T (supply q (arriving ops N))) :
    let start := fun i => looks (F.cfg m).div 0 a + T * i
    start βs.length ≤ N →
    (∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t < T → d.Allows β c (extAt sched (start i + t))) →
    ∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t ≤ T + pullClocks F m → start i + t ≤ N → d.Shown β c (A (start i + t)).outputs := by
  intro start hend hin
  have hdiv := h.waits.div
  have hF := h.waits.solo
  have hTd : (F.cfg m).div ≤ T := Nat.le_of_dvd h.pos hT
  have of : ∀ t, t ≤ N → Of F m (A t) := hA.of hF ho h0
  obtain ⟨e0, r1, r2, r3, r4⟩ := looks_spec hdiv 0 a
  have hs : ∀ i, start i = e0 + T * i := fun i => by show looks _ 0 a + T * i = _; rw [r1, Nat.zero_add]
  have mono : ∀ {i j}, i ≤ j → T * i ≤ T * j := fun h => Nat.mul_le_mul_left T h
  -- the words of the first `t` clocks, with those that were there before
  obtain ⟨came, hcame⟩ : ∃ came : Nat → List Word, ∀ t, came t = q ++ sent ops 0 t := ⟨_, fun _ => rfl⟩
  have all : (came N).length = βs.length := by
    have := congrArg List.length hw
    rw [List.length_map, List.length_map, supply, List.length_append, List.length_map] at this
    rw [hcame, List.length_append, ← arriving_words, List.length_map]
    exact this
  have longer : ∀ e j, (came (e + j)).length = (came e).length + (sent ops e j).length := fun e j => by
    rw [hcame, hcame, sent_add, Nat.zero_add, List.length_append, List.length_append, List.length_append, Nat.add_assoc]
  have more : ∀ e j k, k ≤ (came e).length → (came e).drop k ++ sent ops e j = (came (e + j)).drop k := fun e j k hk => by
    rw [← List.drop_append_of_le_length hk, hcame, hcame, sent_add, Nat.zero_add, List.append_assoc]
  have split : ∀ {k b v}, (supply q (arriving ops N))[k]? = some (b, v) → ∀ {t}, t ≤ N → (t < b → (came t).length ≤ k) ∧ (b ≤ t → (came t)[k]? = some v) := fun h t ht => by
    rw [hcame]; exact supply_split h ht
  -- word `k` with the clock in which it comes
  have word : ∀ k (hk : k < βs.length), ∃ b, (supply q (arriving ops N))[k]? = some (b, wordOf βs[k] 32 f) ∧ b ≤ e0 + T * k ∧ e0 + T * k < b + fifoDepth * T := fun k hk => by
    have h1 : ((supply q (arriving ops N)).map Prod.snd)[k]? = some (wordOf βs[k] 32 f) := by rw [hw, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    rw [List.getElem?_map] at h1
    obtain ⟨⟨b, v⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h1
    obtain rfl : v = wordOf βs[k] 32 f := h3
    have h4 := hi k _ h2
    rw [r1, Nat.zero_add] at h4
    exact ⟨b, h2, h4⟩
  -- when frame `k` begins, no more than `k + 4` words have come
  have few : ∀ k t, t ≤ N → t ≤ e0 + T * k → (came t).length ≤ k + fifoDepth := fun k t htN ht => by
    by_cases hk : k + fifoDepth < βs.length
    · obtain ⟨b, h1, -, h3⟩ := word (k + fifoDepth) hk
      refine (split h1 htN).1 ?_
      rw [Nat.mul_add, Nat.mul_comm T fifoDepth] at h3
      omega
    · obtain ⟨u, rfl⟩ : ∃ u, N = t + u := ⟨N - t, by omega⟩
      rw [longer] at all
      omega
  -- the machine is at home when frame `k` begins, with word `k`, and the frame before was as drawn
  have stage : ∀ k, k ≤ βs.length → Home F m G P ((A (e0 + T * k)).sm m) (A (e0 + T * k)).shared ∧ ((A (e0 + T * k)).sm m).divCount = 0 ∧
      Clean ((A (e0 + T * k)).sm m) ∧ ((A (e0 + T * k)).sm m).tx.data = (came (e0 + T * k)).drop k ∧ k ≤ (came (e0 + T * k)).length ∧
      ∀ i β, i + 1 = k → βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → d.Shown β c (A (e0 + T * i + min t T)).outputs := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [Nat.mul_zero, Nat.add_zero]
        have hN : e0 ≤ N := by rw [hs] at hend; omega
        have hc0 : Clean ((A e0).sm m) := Runs.unlost hF h.waits.autopull h.waits.plain hq (fun j hj => hA j (by omega)) (fun j _ => ho _ (by omega)) (fun j _ => hr _ (by omega)) h0
          (h.waits.at_pull hh).2.1 hc (by
            have h1 := few 0 e0 hN (Nat.le_add_right _ _)
            rw [hcame, List.length_append] at h1
            rw [ht]
            omega)
        have w := h.waits.wait (e := 0) (hA.from 0 e0 (by omega)) (fun j _ => ho _ (by omega)) h0 hh hd (by rw [Nat.zero_add]; exact hc0) fun j hj hdj => by
          rw [ht, ← hcame]
          by_cases hb : 0 < βs.length
          · obtain ⟨b, h1, -, -⟩ := word 0 hb
            obtain rfl : b = a := ha _ h1
            have h2 := r4 j hj hdj
            exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ((split h1 (t := j) (by omega)).1 (by omega)))
          · obtain ⟨u, hu⟩ : ∃ u, N = j + u := ⟨N - j, by omega⟩
            rw [hu, longer] at all
            exact List.eq_nil_of_length_eq_zero (by omega)
        obtain ⟨w1, w2, w3, -, -⟩ := w e0 (Nat.le_refl _)
        rw [Nat.zero_add] at w1 w2 w3
        exact ⟨w1, w2 r2, hc0, by rw [w3, ht, ← hcame]; rfl, Nat.zero_le _, fun i _ hi => absurd hi (Nat.succ_ne_zero i)⟩
    | succ k ih =>
        intro hk
        obtain ⟨i1, i2, i3, i4, i5, -⟩ := ih (by omega)
        have hN : e0 + T * k + T ≤ N := by
          have := mono hk
          rw [hs] at hend
          rw [Nat.mul_succ] at this
          omega
        have next : e0 + T * (k + 1) = e0 + T * k + T := by rw [Nat.mul_succ, Nat.add_assoc]
        obtain ⟨β, hβ⟩ : ∃ β, βs[k]? = some β := ⟨βs[k], List.getElem?_eq_getElem hk⟩
        obtain ⟨b, hwk, hbk, -⟩ := word k hk
        rw [show βs[k] = β by rw [List.getElem?_eq_getElem hk] at hβ; exact Option.some.inj hβ] at hwk
        have m2 := (split hwk (t := e0 + T * k) (by omega)).2 hbk
        obtain ⟨m1, m3⟩ := List.getElem?_eq_some_iff.mp m2
        have j3 := i4
        rw [List.drop_eq_getElem_cons m1, m3] at j3
        have hcT : Clean ((A (e0 + T * k + T)).sm m) := h.waits.unlost hq (A := fun j => A (e0 + T * k + j)) (ops := fun j => ops (e0 + T * k + j)) (hA.from _ T hN)
          (fun j _ => ho _ (by omega)) (fun j _ => hr _ (by omega)) (of _ (by omega)) i1 i2 (by show ((A (e0 + T * k)).sm m).tx.data ≠ []; rw [j3]; exact List.cons_ne_nil _ _) i3 (by
            have h1 := few (k + 1) (e0 + T * k + T) hN (Nat.le_of_eq next.symm)
            rw [longer] at h1
            rw [sent_from]
            show ((A (e0 + T * k)).sm m).tx.data.length + _ ≤ _
            rw [i4, List.length_drop]
            omega)
        obtain ⟨n1, n2, n3, n4, -⟩ := h.frame (hA.from (e0 + T * k) T hN) (fun j _ => ho _ (by omega)) (of _ (by omega)) i1 i2 j3
          (by have := hin k β hβ; rwa [hs] at this) hcT
        rw [next]
        refine ⟨n2, n3, hcT, by rw [n4, more _ _ _ m1], by rw [longer]; omega, fun i β' hi hβ' c t htc => ?_⟩
        obtain rfl : i = k := by omega
        obtain rfl : β' = β := by rw [hβ] at hβ'; exact (Option.some.inj hβ').symm
        exact n1 c t htc
  intro i β hβ c t htc htT htN
  have hi := (List.getElem?_eq_some_iff.mp hβ).1
  rw [hs] at htN ⊢
  obtain ⟨g1, -, -, -, -, g6⟩ := stage (i + 1) hi
  have shown := g6 i β rfl hβ c t htc
  have next : e0 + T * (i + 1) = e0 + T * i + T := by rw [Nat.mul_succ, Nat.add_assoc]
  rw [next] at g1
  have hN : e0 + T * i + T ≤ N := by
    have := mono hi
    rw [hs] at hend
    rw [Nat.mul_succ] at this
    omega
  by_cases h1 : t ≤ T
  · rwa [Nat.min_eq_left h1] at shown
  · -- the next frame has begun, but the delay of its `pull` still runs
    rw [Nat.min_eq_right (by omega)] at shown
    obtain ⟨j, rfl⟩ : ∃ j, t = T + j := ⟨t - T, by omega⟩
    have same := h.waits.hold (hA.from (e0 + T * i + T) j (by omega)) (fun j _ => ho _ (by omega)) (of _ hN) g1 (Nat.le_refl j) (by omega)
    rw [← Nat.add_assoc, (of _ (by omega)).outputs (of _ hN) same]
    exact shown

/-- **Frame after frame at the pace of the program, on the model.** As `fed`, for the host that
starts with an empty TX FIFO and whose word `i` is there from clock `a + T * i` on. -/
theorem Drawing.Again.gapless (h : d.Again P F m G T f []) (hq : ∀ p, mute (F.cfg m) (decode (F.imemFn p)).op = true) (hT : (F.cfg m).div ∣ T)
    {A : Nat → ChipState} {ops : Nat → Option HostOp} {sched : List (Nat × BitVec 20)} {N : Nat} (hA : Runs A ops (padOf sched) N)
    (ho : ∀ t, t < N → fair m (ops t) = true) (hr : ∀ t, t < N → took m ((A t).sm m) (ops t) = []) (h0 : Of F m (A 0)) (hh : Home F m G P ((A 0).sm m) (A 0).shared)
    (hd : ((A 0).sm m).divCount = 0) (ht : ((A 0).sm m).tx.data = []) (hc : Clean ((A 0).sm m)) {βs : List (Nat → Bool)} {a : Nat}
    (hw : ∀ i, (arriving ops N)[i]? = βs[i]?.map fun β => (a + T * i, wordOf β 32 f)) :
    let start := fun i => looks (F.cfg m).div 0 a + T * i
    start βs.length ≤ N →
    (∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t < T → d.Allows β c (extAt sched (start i + t))) →
    ∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t ≤ T + pullClocks F m → start i + t ≤ N → d.Shown β c (A (start i + t)).outputs :=
  h.fed hq hT hA ho hr h0 hh hd ht hc
    (List.ext_getElem? fun i => by show ((arriving ops N).map Prod.snd)[i]? = _; rw [List.getElem?_map, hw, List.getElem?_map, Option.map_map]; rfl)
    (fun x (hx : (arriving ops N)[0]? = some x) => by
      rw [hw] at hx
      obtain ⟨β, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      rw [Nat.mul_zero, Nat.add_zero])
    fun i x (hx : (arriving ops N)[i]? = some x) => by
      rw [hw] at hx
      obtain ⟨β, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨r, r1, -, r3, -⟩ := looks_spec h.waits.div 0 a
      have := looks_lt h.waits.div (Nat.zero_le a)
      have := Nat.le_of_dvd h.pos hT
      show a + T * i ≤ _ ∧ _ < a + T * i + 4 * T
      omega

end Frames

/-! ## At the pins -/

/-- A host that doesn't read register `a` sees nothing of it. -/
theorem readsOf_nothing {α : Type} (a : BitVec 7) : ∀ (xs : List SpiAct) (vs : List α), (∀ x ∈ xs, x ≠ .read a) → readsOf a xs vs = []
  | [], _, _ => by simp [readsOf]
  | .write _ _ :: xs, vs, h => by rw [readsOf]; exact readsOf_nothing a xs vs fun x hx => h x (List.mem_cons_of_mem _ hx)
  | .rest _ :: xs, vs, h => by rw [readsOf]; exact readsOf_nothing a xs vs fun x hx => h x (List.mem_cons_of_mem _ hx)
  | .read _ :: _, [], _ => by simp [readsOf]
  | .read b :: xs, _ :: vs, h => by
      have hb : b ≠ a := fun hb => h _ List.mem_cons_self (by rw [hb])
      rw [readsOf, ite_eq_right hb]
      exact readsOf_nothing a xs vs fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- **A host that keeps up.** It queues the words `q` for machine `m`, up to four, switches the
machine on, and then does `xs`: it writes the other words, rests, and reads registers if it likes,
but not the RX FIFO of this machine. All words together are `vs`. The first one is there from clock
`a` after the switch on, which is 0 if one was queued. None of the others is late, and none comes
before there is room for it (`OnTime`). A frame takes `T` clocks, `div` is the clock divider, and
when the last frame is over the session goes on for `S` clocks at least. -/
structure KeepsUp (m : Fin 3) (div T S : Nat) (vs : List Word) (a : Nat) (q : List Word) (xs : List SpiAct) : Prop where
  acts : xs.all (okAct m) = true
  silent : ∀ x ∈ xs, x ≠ .read (Reg.rxf m)
  words : (supply q (arrivals 3 xs)).map Prod.snd = vs
  first : ∀ x, (supply q (arrivals 3 xs))[0]? = some x → x.1 = a
  onTime : OnTime (looks div 0 a) T (supply q (arrivals 3 xs))
  lasts : looks div 0 a + T * vs.length + S ≤ 3 + lasting xs

/-- No more words are queued than the TX FIFO has places. -/
theorem KeepsUp.queue {m : Fin 3} {div T S a : Nat} {vs q : List Word} {xs : List SpiAct} (k : KeepsUp m div T S vs a q xs) : q.length ≤ fifoDepth :=
  Nat.le_of_not_lt fun h => by
    have h1 := (k.onTime fifoDepth (0, q[fifoDepth]) (by
      rw [supply, List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, List.getElem?_eq_getElem h]; rfl)).2
    rw [Nat.mul_comm T] at h1
    exact absurd h1 (by omega)

/-- **Every host that keeps up, on the Verilog.** From reset, the host sends over the SPI pins the
writes `ws`, which load a program, and the words `q`, if it likes (`hm`), switches the machines of
`mask` on, and then does `xs`: it sends the rest of the words, one for each of the payloads `βs`, in
any rhythm in which none is late and none comes before there is room for it (`k`). A frame takes `T`
clocks, a multiple of the clock divider, and after them the program is back at its `pull` (`h`). It
puts nothing into the RX FIFO (`hq`). The input pins have the levels of `s`, which are high until
the machines are on and fit the drawing in the first `T` clocks of every frame.

Then nothing is lost, for any number of words, and frame `i` begins `looks div 0 a + T * i` clocks
after the switch, whenever its word came. It is as drawn for `T` clocks and for as many more as the
`pull` of the next frame takes with its delay (`pullClocks`), as long as the session lasts. If that
is the whole drawing, no frame cuts off the one before it. -/
theorem Drawing.fed_on_pins {d : Drawing} {P : Nat} {ws : List (BitVec 7 × Word)} {st : ChipState} {m : Fin 3} {mask : Nat} {G : List (List Nat)} {T div : Nat}
    {f : Nat → Level} (hb : Boots ws st) (hdiv : ((switched st mask).cfg m).div = div) (h : d.again P (switched st mask) m G T f [] = true)
    (hq : ((List.range 32).all fun p => mute ((switched st mask).cfg m) (decode ((switched st mask).imemFn (BitVec.ofNat 5 p))).op) = true)
    (hc : Clean ((switched st mask).sm m)) (hd : div ∣ T) {βs : List (Nat → Bool)} {S a : Nat} {q : List Word} {xs : List SpiAct}
    (k : KeepsUp m div T S (βs.map fun β => wordOf β 32 f) a q xs) (hm : q = [] ∨ mask < 16) {s : List (Nat × BitVec 20)} (hs : highUntil (onClock ws q.length) s = true) :
    let run := loopF ((bootThen (ws ++ txW m q) mask xs).flatMap SpiAct.wave) 0 resetF (.stimulus s)
    let start := fun i => looks div 0 a + T * i
    (∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t < T → d.Allows β c (extAt s (onClock ws q.length + (start i + t)))) →
    ∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t ≤ T + pullClocks (switched st mask) m → start i + t < 3 + lasting xs →
      d.Shown β c (outIn run.1 (onClock ws q.length + (start i + t))) := by
  subst hdiv
  have h := Drawing.again_spec h
  obtain ⟨A, ops, a1, a2, a3, a4, a5, a6, a7⟩ := session_run hb m q mask k.acts (s := s) hs
  have a1 : A 0 = q.foldl (fun st v => push st m v) (switched st mask) := a1.trans (by
    rcases hm with rfl | hm
    · rfl
    · exact ready_eq m ⟨mask, hm⟩ q (st := withSync (UartTx.idlePads st.outputs) (UartTx.idlePads st.outputs) st) (atRest_iff.mp hb.rest).1)
  generalize onClock ws q.length = K at *
  generalize switched st mask = F at *
  generalize ws ++ txW m q = w at *
  intro run start hin
  -- leave the RX FIFO untouched
  have quiet : ∀ t, t < 3 + lasting xs → took m ((A t).sm m) (ops t) = [] := by
    rw [readsOf_nothing _ _ _ fun x hx => by
      rcases List.mem_append.mp hx with h1 | h1
      · obtain ⟨w, -, rfl⟩ := List.mem_map.mp h1; exact nofun
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact nofun
        · exact k.silent x h1, List.nil_append, rxOfR, a6] at a7
    have h1 := congrArg List.length a7
    simp only [List.length_map, List.length_append] at h1
    have h2 : taken m A ops 0 (3 + lasting xs) = [] := List.eq_nil_of_length_eq_zero (by omega)
    intro t ht
    exact List.flatMap_eq_nil_iff.mp h2 t (List.mem_range'_1.mpr ⟨Nat.zero_le t, by omega⟩)
  -- the machine is at home, and the queue is in its FIFO
  have e0 : A 0 = like F m { F.sm m with tx := ⟨q⟩ } F.shared F.sync1 F.sync2 := by
    have e : F = like F m (F.sm m) F.shared F.sync1 F.sync2 := (of_self h.waits.host).eq
    rw [a1]
    conv => lhs; rw [e]
    rw [pushes_like h.waits.solo.size F.shared F.sync1 F.sync2 q (F.sm m) (by rw [h.waits.tx, List.length_nil, Nat.zero_add]; exact k.queue), h.waits.tx, List.nil_append]
  have s0 : (A 0).sm m = { F.sm m with tx := ⟨q⟩ } := by rw [e0, sm_like h.waits.solo.size, ite_eq_left rfl]
  have o0 : Of F m (A 0) := by rw [e0]; exact Of.like h.waits.solo _ _ _ h.waits.host
  obtain ⟨β0, h1, h2⟩ := home_self F m G P
  have key := h.fed (mute_spec hq) hd a2 a3 quiet o0 (by rw [s0, e0]; exact ⟨β0, Similar.trans (b := F.sm m) rfl h1, h2⟩) (by rw [s0]; exact h.waits.phase) (q := q) (by rw [s0])
    (by rw [s0]; exact ⟨hc.over, hc.under, hc.stall⟩) (a := a) (by rw [a4]; exact k.words) (by rw [a4]; exact k.first) (by rw [a4]; exact k.onTime)
    (by have := k.lasts; rw [List.length_map] at this; exact Nat.le_trans (Nat.le_add_right _ S) this) fun i β hi c t ht hT' => by
      have := hin i β hi c t ht hT'
      simp only [extAt_later]
      exact this
  intro i β hi c t ht hp hN
  rw [a5 _ hN]
  exact key i β hi c t ht hp (Nat.le_of_lt hN)

/-! ## A host at the pace of the program -/

/-- A host that sends the words `vs` for machine `m`, one every `T` clocks, and then rests for `r`
clocks. -/
def feed (m : Fin 3) (T : Nat) (vs : List Word) (r : Nat) : List SpiAct := vs.flatMap (fun v => [.write (Reg.txf m) v, .rest (T - 326)]) ++ [.rest r]

/-- The clocks in which the words of `feed` are there, one every `T` clocks. -/
theorem arrivals_feed {m : Fin 3} {T : Nat} (hT : 326 ≤ T) (r : Nat) : ∀ (vs : List Word) (k i : Nat),
    (arrivals k (feed m T vs r))[i]? = vs[i]?.map fun v => (k + 323 + T * i, v)
  | [], _, _ => rfl
  | v :: vs, k, i => by
      have f : feed m T (v :: vs) r = .write (Reg.txf m) v :: .rest (T - 326) :: feed m T vs r := by
        simp only [feed, List.flatMap_cons, List.cons_append, List.nil_append]
      have e : arrivals k (feed m T (v :: vs) r) = (k + 323, v) :: arrivals (k + 326 + (T - 326)) (feed m T vs r) := by rw [f, arrivals, arrivals]
      rw [e]
      cases i with
      | zero => rw [List.getElem?_cons_zero, List.getElem?_cons_zero, Option.map_some, Nat.mul_zero, Nat.add_zero]
      | succ i =>
          rw [List.getElem?_cons_succ, List.getElem?_cons_succ, arrivals_feed hT r vs, Nat.mul_succ,
            show k + 326 + (T - 326) + 323 + T * i = k + 323 + (T * i + T) by omega]

/-- The session of `feed` takes `T` clocks for each word, and then `r` more. -/
theorem lasting_feed {m : Fin 3} {T : Nat} (hT : 326 ≤ T) (r : Nat) : ∀ vs : List Word, lasting (feed m T vs r) = T * vs.length + r
  | [] => by show r + 0 = _; rw [List.length_nil, Nat.mul_zero, Nat.zero_add]; rfl
  | v :: vs => by
      have e : lasting (feed m T (v :: vs) r) = 326 + (T - 326 + lasting (feed m T vs r)) := rfl
      rw [e, lasting_feed hT r vs, List.length_cons, Nat.mul_succ]
      omega

/-- `feed` writes words and rests, and reads nothing. -/
theorem feed_acts (m : Fin 3) (T : Nat) (vs : List Word) (r : Nat) : (feed m T vs r).all (okAct m) = true ∧ ∀ x ∈ feed m T vs r, ∀ a, x ≠ .read a := by
  have key : ∀ x ∈ feed m T vs r, okAct m x = true ∧ ∀ a, x ≠ .read a := fun x hx => by
    simp only [feed, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨v, -, rfl | rfl⟩ | rfl
    · exact ⟨decide_eq_true rfl, nofun⟩
    · exact ⟨rfl, nofun⟩
    · exact ⟨rfl, nofun⟩
  exact ⟨List.all_eq_true.mpr fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩

/-- The host of `feed` keeps up with the program: it sends a word every `T` clocks, which is at
least the 326 clocks of an SPI transfer, and rests long enough at the end. -/
theorem feed_keepsUp {m : Fin 3} {div T S r : Nat} (h0 : 0 < div) (hd : div ≤ T) (hT : 326 ≤ T) (hr : 326 + div + S ≤ r) (vs : List Word) :
    KeepsUp m div T S vs 326 [] (feed m T vs r) := by
  have n := looks_lt h0 (Nat.zero_le 326)
  have e : ∀ i x, (arrivals 3 (feed m T vs r))[i]? = some x → x.1 = 326 + T * i := fun i x hx => by
    rw [arrivals_feed hT] at hx
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    rfl
  refine ⟨(feed_acts m T vs r).1, fun x hx => (feed_acts m T vs r).2 x hx _, List.ext_getElem? fun i => ?_, fun x hx => ?_, fun i x hx => ?_, ?_⟩
  · show ((arrivals 3 (feed m T vs r)).map Prod.snd)[i]? = _
    rw [List.getElem?_map, arrivals_feed hT, Option.map_map]
    exact Option.map_id_fun' ▸ rfl
  · rw [e 0 x hx, Nat.mul_zero, Nat.add_zero]
  · obtain ⟨n1, n2, -, n3, -⟩ := looks_spec h0 0 326
    rw [e i x hx, fifoDepth]
    omega
  · rw [lasting_feed hT]
    omega

/-- A host that fills the TX FIFO before it switches the machine on, and then sends a word every `T`
clocks, keeps up too. -/
theorem filled_keepsUp {m : Fin 3} {div T S r : Nat} (h0 : 0 < div) (hT : 326 ≤ T) (hr : fifoDepth * T + S ≤ r) (vs : List Word) :
    KeepsUp m div T S vs 0 (vs.take fifoDepth) (feed m T (vs.drop fifoDepth) r) := by
  have z : looks div 0 0 = 0 := by
    have := looks_lt h0 (Nat.le_refl 0)
    obtain ⟨n, n1, ⟨u, rfl⟩, -⟩ := looks_spec h0 0 0
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · rw [n1]
      rfl
    · have := Nat.le_mul_of_pos_right div hu
      omega
  -- word `i`, and the clock in which it is there
  have e : ∀ i x, (supply (vs.take fifoDepth) (arrivals 3 (feed m T (vs.drop fifoDepth) r)))[i]? = some x →
      i < fifoDepth ∧ x.1 = 0 ∨ fifoDepth ≤ i ∧ x.1 = 326 + T * (i - fifoDepth) := fun i x hx => by
    unfold supply at hx
    by_cases hi : i < (vs.take fifoDepth).length
    · rw [List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map] at hx
      obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      rw [List.length_take] at hi
      exact .inl ⟨by omega, rfl⟩
    · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, arrivals_feed hT] at hx
      obtain ⟨v, h1, rfl⟩ := Option.map_eq_some_iff.mp hx
      have h2 := (List.getElem?_eq_some_iff.mp h1).1
      rw [List.length_drop] at h2
      rw [List.length_take] at hi h2 ⊢
      have h3 : min fifoDepth vs.length = fifoDepth := by omega
      rw [h3] at hi ⊢
      exact .inr ⟨by omega, rfl⟩
  refine ⟨(feed_acts m T _ r).1, fun x hx => (feed_acts m T _ r).2 x hx _, ?_, fun x hx => ?_, fun i x hx => ?_, ?_⟩
  · have h2 : (arrivals 3 (feed m T (vs.drop fifoDepth) r)).map Prod.snd = vs.drop fifoDepth := List.ext_getElem? fun i => by
      rw [List.getElem?_map, arrivals_feed hT, Option.map_map]
      exact Option.map_id_fun' ▸ rfl
    rw [supply, List.map_append, h2, List.map_map]
    conv => rhs; rw [← List.take_append_drop fifoDepth vs]
    exact congrArg (· ++ _) (List.map_id _)
  · rcases e 0 x hx with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (by decide)
  · rw [z, Nat.zero_add]
    rcases e i x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, Nat.zero_add]
      exact ⟨Nat.zero_le _, by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right h1 (by omega)⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = fifoDepth + j := ⟨i - fifoDepth, by omega⟩
      rw [h2, Nat.add_sub_cancel_left, Nat.mul_add, Nat.mul_comm T fifoDepth, fifoDepth]
      omega
  · rw [z, lasting_feed hT, List.length_drop]
    have h1 : T * vs.length ≤ T * (vs.length - fifoDepth) + fifoDepth * T := by
      rw [Nat.mul_comm fifoDepth T, ← Nat.mul_add]
      exact Nat.mul_le_mul_left T (by omega)
    omega

/-- **Frame after frame at the pace of the program, on the Verilog.** From reset, the host sends
over the SPI pins the writes `ws`, which load a program, and switches the machines of `mask` on.
Then it sends a word for each of the payloads `βs`, one every `T` clocks (`feed`), where `T` is a
multiple of the clock divider, at least the 326 clocks that a word takes, and the clocks after which
the program is back at its `pull` (`h`). The program puts nothing into the RX FIFO (`hq`). The input
pins have the levels of `s`, which are high until the machines are on and fit the drawing in the
first `T` clocks of every frame.

Then nothing is lost, for any number of words, and frame `i` begins `looks div 0 326 + T * i` clocks
after the switch. It is as drawn for `T` clocks and for as many more as the `pull` of the next frame
takes with its delay (`pullClocks`), as long as the session lasts. If that is the whole drawing, no
frame cuts off the one before it. -/
theorem Drawing.gapless_on_pins {d : Drawing} {P : Nat} {ws : List (BitVec 7 × Word)} {st : ChipState} {m : Fin 3} {mask : Nat} {G : List (List Nat)} {T div : Nat}
    {f : Nat → Level} (hb : Boots ws st) (hdiv : ((switched st mask).cfg m).div = div) (h : d.again P (switched st mask) m G T f [] = true)
    (hq : ((List.range 32).all fun p => mute ((switched st mask).cfg m) (decode ((switched st mask).imemFn (BitVec.ofNat 5 p))).op) = true)
    (hc : Clean ((switched st mask).sm m)) (hd : div ∣ T) (hT : 326 ≤ T) {r : Nat} (hr : 326 + div ≤ r) (βs : List (Nat → Bool)) {s : List (Nat × BitVec 20)}
    (hs : highUntil (onClock ws 0) s = true) :
    let run := loopF ((bootThen ws mask (feed m T (βs.map fun β => wordOf β 32 f) r)).flatMap SpiAct.wave) 0 resetF (.stimulus s)
    let start := fun i => looks div 0 326 + T * i
    (∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t < T → d.Allows β c (extAt s (onClock ws 0 + (start i + t)))) →
    ∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t ≤ T + pullClocks (switched st mask) m → start i + t < 3 + (T * βs.length + r) →
      d.Shown β c (outIn run.1 (onClock ws 0 + (start i + t))) := by
  have key := Drawing.fed_on_pins hb hdiv h hq hc hd (βs := βs)
    (feed_keepsUp (S := 0) (hdiv ▸ (Drawing.again_spec h).waits.div) (Nat.le_of_dvd (by omega) hd) hT hr (βs.map fun β => wordOf β 32 f)) (.inl rfl) hs
  rw [lasting_feed hT, List.length_map, show ws ++ txW m [] = ws from List.append_nil ws] at key
  exact key

end Wave
