import Corollary.Lanes.Thread

/-!
# One evaluation covers every lane

This is where the packed model pays off. `check` runs all lanes and evaluates a condition on the
trace and the final state of each of them, after as many cycles as that lane's run is long. It's an
ordinary function that returns true or false, and Lean's kernel computes it. `check_sound` turns
`check … = true` into a statement about the run of the real model in every lane. `run_all`,
`collect_all`, `queue_all`, `feed_all` and `ops_all` say the same in the form that the protocol
theorems need: one evaluation, and then a theorem for every byte.

The levels from outside come as stretches of constant levels. `segments` computes them from the
stimulus of each lane. We don't prove anything about `segments`, because `check` tests its result
(`fits`).
-/

namespace Corollary.Lanes

open Corollary.Proofs

/-! ## Stimulus schedules -/

/-- `k l`, with the list `l` computed first, but not what is in it. -/
def forceSpine {α β : Type _} : List α → (List α → β) → β
  | [], k => k []
  | x :: l, k => forceSpine l fun l => k (x :: l)

/-- `forceSpine` doesn't change the value. -/
@[simp] theorem forceSpine_eq {α β : Type _} : ∀ (l : List α) (k : List α → β), forceSpine l k = k l
  | [], _ => rfl
  | x :: l, k => by simp [forceSpine, forceSpine_eq l]

/-- `k` gets the level after the entries of `s` up to cycle `c`, with `v` as the level before them,
and the rest of `s`. -/
def reach {β : Type _} (c : Nat) (k : BitVec 20 → List (Nat × BitVec 20) → β) :
    BitVec 20 → List (Nat × BitVec 20) → β
  | v, [] => k v []
  | v, (c', v') :: s => if c' ≤ c then reach c k v' s else k v ((c', v') :: s)

/-- The levels of all lanes, packed. -/
def packLevels : List (Nat × List (Nat × BitVec 20)) → Nat
  | [] => 0
  | (v, _) :: l => v + 2 ^ 64 * packLevels l

/-- Every lane moved on to cycle `c`. -/
def reachAll {β : Type _} (c : Nat) : List (Nat × List (Nat × BitVec 20)) →
    (List (Nat × List (Nat × BitVec 20)) → β) → β
  | [], k => k []
  | (v, s) :: l, k =>
      reach c (fun v s => force v.toNat fun v => reachAll c l fun l => k ((v, s) :: l)) (BitVec.ofNat 20 v) s

/-- The first cycle in which a lane changes, at most `N`. -/
def nextChange (N : Nat) : List (Nat × List (Nat × BitVec 20)) → Nat
  | [] => N
  | (_, []) :: l => nextChange N l
  | (_, (c, _) :: _) :: l => force (nextChange N l) fun m => if c < m then c else m

/-- The stretches `(k, E)` of constant levels from cycle `c` to cycle `N`. -/
def segmentsFrom (N : Nat) : Nat → Nat → List (Nat × List (Nat × BitVec 20)) → List (Nat × Nat)
  | 0, _, _ => []
  | fuel + 1, c, l =>
      if N ≤ c then [] else
      reachAll c l fun l => force (packLevels l) fun E => force (nextChange N l) fun c' =>
      force (c' - c) fun k => (k, E) :: segmentsFrom N fuel c' l

/-- `x` put into an increasing list, unless it's there already. -/
def insertNew (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x < y then x :: y :: l else if x = y then y :: l else y :: insertNew x l

/-- The stimulus of `n` lanes as stretches of constant levels, with one stage for each different
length `N a` of a run. -/
def segments (n : Nat) (N : Nat → Nat) (sched : Nat → List (Nat × BitVec 20)) : List (List (Nat × Nat)) :=
  let l := (List.range n).map fun a => (2 ^ 20 - 1, sched a)
  forceSpine ((List.range n).foldl (fun Ns a => force (N a) fun x => forceSpine (insertNew x Ns) id) []) fun Ns =>
  (Ns.zip (0 :: Ns)).map fun (c', c) => segmentsFrom c' (c' - c + 1) c l

/-- Whether the stretches give lane `a` the levels of `s` from cycle `c` on. `v` is the level before
`s`. -/
def fits (a : Nat) : List (Nat × Nat) → Nat → BitVec 20 → List (Nat × BitVec 20) → Bool
  | [], _, _, _ => true
  | (k, E) :: segs, c, v, s =>
      reach c (fun v s => decide (get 20 E a = v) &&
        (match s with
          | [] => true
          | (c', _) :: _ => decide (c + k ≤ c')) &&
        force (c + k) fun c => fits a segs c v s) v s

/-- Whether the cycles in a schedule only go up. -/
def ordered : List (Nat × BitVec 20) → Bool
  | (c, _) :: (c', v') :: s => decide (c ≤ c') && ordered ((c', v') :: s)
  | _ => true

/-- The level in cycle `c`, if `v` is the level before `s`. -/
def levelAt (v : BitVec 20) (s : List (Nat × BitVec 20)) (c : Nat) : BitVec 20 :=
  (s.filter fun (c', _) => c' ≤ c).foldl (fun _ (_, v) => v) v

/-- In an ordered schedule nothing comes before the first entry. -/
theorem ordered_head {c : Nat} {v : BitVec 20} : ∀ {s : List (Nat × BitVec 20)}, ordered ((c, v) :: s) = true →
    ∀ x ∈ s, c ≤ x.1
  | [], _, x, hx => by simp at hx
  | (c', v') :: s, h, x, hx => by
      simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Nat.le_trans h.1 (ordered_head h.2 x hx)

/-- The rest of an ordered schedule is ordered. -/
theorem ordered_tail {x : Nat × BitVec 20} : ∀ {s : List (Nat × BitVec 20)}, ordered (x :: s) = true →
    ordered s = true
  | [], _ => rfl
  | _ :: _, h => by
      simp only [ordered, Bool.and_eq_true] at h
      exact h.2

/-- `reach` moves on in the schedule without changing any later level. -/
theorem reach_spec {β : Type _} (c : Nat) (k : BitVec 20 → List (Nat × BitVec 20) → β) :
    ∀ (v : BitVec 20) (s : List (Nat × BitVec 20)), ordered s = true →
      ∃ v' s', reach c k v s = k v' s' ∧ ordered s' = true ∧ ∀ c', c ≤ c' → levelAt v s c' = levelAt v' s' c'
  | v, [], _ => ⟨v, [], rfl, rfl, fun _ _ => rfl⟩
  | v, (c0, v0) :: s, h => by
      rw [reach]
      split
      · rename_i h0
        obtain ⟨v', s', h1, h2, h3⟩ := reach_spec c k v0 s (ordered_tail h)
        refine ⟨v', s', h1, h2, fun c' hc => ?_⟩
        rw [← h3 c' hc]
        simp [levelAt, show c0 ≤ c' by omega]
      · exact ⟨v, _, rfl, h, fun _ _ => rfl⟩

/-- If `fits` says yes, the stretches have the levels of the schedule. -/
theorem fits_sound (s0 : List (Nat × BitVec 20)) (a : Nat) : ∀ (segs : List (Nat × Nat)) (c : Nat) (v : BitVec 20)
    (s : List (Nat × BitVec 20)), ordered s = true → (∀ c', c ≤ c' → extAt s0 c' = levelAt v s c') →
      fits a segs c v s = true → Fits s0 a c segs
  | [], _, _, _, _, _, _ => trivial
  | (k, E) :: segs, c, v, s, ho, hs, h => by
      rw [fits] at h
      obtain ⟨v', s', h1, h2, h3⟩ := reach_spec c (fun v s => decide (get 20 E a = v) &&
        (match s with
          | [] => true
          | (c', _) :: _ => decide (c + k ≤ c')) &&
        force (c + k) fun c => fits a segs c v s) v s ho
      rw [h1] at h
      simp only [force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h4, h5⟩, h6⟩ := h
      refine ⟨fun j hj => ?_, fits_sound s0 a segs (c + k) v' s' h2
        (fun c' hc => by rw [hs c' (by omega), h3 c' (by omega)]) h6⟩
      rw [hs (c + j) (by omega), h3 (c + j) (by omega), h4]
      have hf : s'.filter (fun (c', _) => decide (c' ≤ c + j)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        match s', h5, h2, hx with
        | (c0, v0) :: s', h5, h2, hx =>
            have h5 : c + k ≤ c0 := by simpa using h5
            have : c0 ≤ x.1 := by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Nat.le_refl _
              · exact ordered_head h2 x hx
            simp; omega
      simp [levelAt, hf]

/-! ## The check -/

/-- `k l`, with the stretches in `l` computed first. -/
def forceSegs {β : Type _} : List (Nat × Nat) → (List (Nat × Nat) → β) → β
  | [], k => k []
  | (c, E) :: l, k => force c fun c => force E fun E => forceSegs l fun l => k ((c, E) :: l)

/-- `forceSegs` doesn't change the value. -/
@[simp] theorem forceSegs_eq {β : Type _} : ∀ (l : List (Nat × Nat)) (k : List (Nat × Nat) → β), forceSegs l k = k l
  | [], _ => rfl
  | (c, E) :: l, k => by simp [forceSegs, forceSegs_eq l]

/-- `k l`, with the stages in `l` computed first. -/
def forceStages {β : Type _} : List (List (Nat × Nat)) → (List (List (Nat × Nat)) → β) → β
  | [], k => k []
  | s :: l, k => forceSegs s fun s => forceStages l fun l => k (s :: l)

/-- `forceStages` doesn't change the value. -/
@[simp] theorem forceStages_eq {β : Type _} : ∀ (l : List (List (Nat × Nat))) (k : List (List (Nat × Nat)) → β),
    forceStages l k = k l
  | [], _ => rfl
  | s :: l, k => by simp [forceStages, forceStages_eq l]

/-- `k l`, with the threads in `l` computed first. -/
def forceThreads {β : Type _} : List Thread → (List Thread → β) → β
  | [], k => k []
  | t :: l, k => t.norm fun t => forceThreads l fun l => k (t :: l)

/-- `forceThreads` doesn't change the value. -/
@[simp] theorem forceThreads_eq {β : Type _} : ∀ (l : List Thread) (k : List Thread → β), forceThreads l k = k l
  | [], _ => rfl
  | t :: l, k => by simp [forceThreads, forceThreads_eq l]

/-- The thread that lane `a` is in. -/
def threadOf (a : Nat) : List Thread → Option Thread
  | [] => none
  | t :: l => if flag t.lanes a then some t else threadOf a l

/-- If `threadOf` finds a thread, it's one of the list and the lane is in it. -/
theorem threadOf_mem {a : Nat} {t : Thread} : ∀ {l : List Thread}, threadOf a l = some t →
    t ∈ l ∧ flag t.lanes a = true
  | [], h => by simp [threadOf] at h
  | s :: l, h => by
      rw [threadOf] at h
      split at h
      · rename_i hf
        obtain rfl := Option.some.inj h
        exact ⟨by simp, hf⟩
      · obtain ⟨h1, h2⟩ := threadOf_mem h
        exact ⟨by simp [h1], h2⟩

/-- Run the threads `ts` from cycle `c` on over the stages, and evaluate `post` for each of the
`lanes` at the end of the stage where its run of `N a` cycles is over. It's false if there's no such
stage. -/
def runStages (u : Nat) (F : ChipState) (prog : List Instr) (N : Nat → Nat)
    (post : Nat → List (Nat × Nat × Nat) → List Thread → Bool) :
    List (List (Nat × Nat)) → Nat → List Thread → List (Nat × Nat × Nat) → List Nat → Bool
  | [], _, _, _, lanes => lanes.isEmpty
  | segs :: rest, c, ts, R, lanes =>
      runOver u F prog segs c ts R fun ts R => force (c + cycles segs) fun c =>
      (forceSpine R.reverse fun R => lanes.all fun a => N a != c || post a R ts) &&
      forceSpine (lanes.filter fun a => N a != c) fun lanes => runStages u F prog N post rest c ts R lanes

/-- **Run all lanes and test each of them.** `post` is evaluated for each of the `lanes`, on its
trace and its state after `N a` cycles. `F` is what doesn't change of the chip, `sched` the
stimulus, and `stages` the same as stretches of constant levels. It's false if a lane got lost, if
the stages don't fit the stimulus, or if a run doesn't end with a stage. -/
def check (n : Nat) (F : ChipState) (sched : Nat → List (Nat × BitVec 20)) (N : Nat → Nat)
    (stages : List (List (Nat × Nat))) (ts : List Thread) (lanes : List Nat)
    (post : Nat → List (Nat × ChipOut × BitVec 20) → World → Bool) : Bool :=
  force (ones n) fun u => forceSpine (program F) fun prog => forceThreads ts fun ts => forceStages stages fun stages =>
  (forceSpine stages.flatten fun segs =>
    lanes.all fun a => ordered (sched a) && fits a segs 0 (BitVec.allOnes 20) (sched a)) &&
  runStages u F prog N (fun a R ts => match threadOf a ts with
    | some t => post a (laneRows R a) (t.at F sched a)
    | none => false) stages 0 ts [] lanes

-- only the kernel evaluates a check, and the elaborator must not try to
attribute [irreducible] check

/-- Stretches fit if the first part fits and then the second. -/
theorem fits_append {s : List (Nat × BitVec 20)} {a : Nat} : ∀ {l r : List (Nat × Nat)} {c : Nat},
    Fits s a c (l ++ r) → Fits s a c l ∧ Fits s a (c + cycles l) r
  | [], _, _, h => ⟨trivial, h⟩
  | (k, E) :: l, r, c, h => by
      obtain ⟨h1, h2⟩ := fits_append (l := l) h.2
      refine ⟨⟨h.1, h1⟩, ?_⟩
      rwa [show c + cycles ((k, E) :: l) = c + k + cycles l by simp [cycles]; omega]

/-- If `runStages` says yes, every lane's run ends in a state that is right and satisfies `post`. -/
theorem runStages_sound {n a : Nat} (ha : a < n) {F : ChipState} {sched : Nat → List (Nat × BitVec 20)} {w : World}
    {N : Nat → Nat} {post : Nat → List (Nat × Nat × Nat) → List Thread → Bool} :
    ∀ (stages : List (List (Nat × Nat))) (c : Nat) (ts : List Thread) (R : List (Nat × Nat × Nat)) (lanes : List Nat),
      runStages (ones n) F (program F) N post stages c ts R lanes = true → a ∈ lanes → Right F sched a w c ts R →
      Fits (sched a) a c stages.flatten → ∃ ts R, Right F sched a w (N a) ts R ∧ post a R.reverse ts = true
  | [], _, _, _, lanes, h, hl, _, _ => by
      rw [runStages, List.isEmpty_iff] at h
      simp [h] at hl
  | segs :: rest, c, ts, R, lanes, h, hl, hr, hf => by
      rw [List.flatten_cons] at hf
      obtain ⟨h1, h2⟩ := fits_append hf
      rw [runStages] at h
      obtain ⟨ts', R', h3, h4⟩ := runOver_right ha F sched w _ segs c ts R
      rw [h3] at h
      simp only [force_eq, forceSpine_eq, Bool.and_eq_true] at h
      by_cases hN : N a = c + cycles segs
      · refine ⟨ts', R', hN ▸ h4 hr h1, ?_⟩
        simpa [hN] using List.all_eq_true.mp h.1 a hl
      · exact runStages_sound ha rest _ ts' R' _ h.2 (List.mem_filter.mpr ⟨hl, by simpa using hN⟩) (h4 hr h1) h2

/-- What `check` tests, taken apart. -/
theorem check_facts {n : Nat} {F : ChipState} {sched : Nat → List (Nat × BitVec 20)} {N : Nat → Nat}
    {stages : List (List (Nat × Nat))} {ts : List Thread} {lanes : List Nat}
    {post : Nat → List (Nat × ChipOut × BitVec 20) → World → Bool}
    (h : check n F sched N stages ts lanes post = true) {a : Nat} (hl : a ∈ lanes) :
    Fits (sched a) a 0 stages.flatten ∧ runStages (ones n) F (program F) N (fun a R ts => match threadOf a ts with
      | some t => post a (laneRows R a) (t.at F sched a)
      | none => false) stages 0 ts [] lanes = true := by
  simp only [check, force_eq, forceSpine_eq, forceThreads_eq, forceStages_eq, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1 a hl
  rw [Bool.and_eq_true] at h1
  exact ⟨fits_sound (sched a) a _ 0 _ _ h1.1 (fun _ _ => rfl) h1.2, h.2⟩

/-- **What `check` tells us.** If it's true, then the run of every lane that it was given ends in a
state and with a trace that satisfy `post`. -/
theorem check_sound {n : Nat} {F : ChipState} {sched : Nat → List (Nat × BitVec 20)} {N : Nat → Nat}
    {stages : List (List (Nat × Nat))} {ts : List Thread} {lanes : List Nat}
    {post : Nat → List (Nat × ChipOut × BitVec 20) → World → Bool}
    (h : check n F sched N stages ts lanes post = true) {a : Nat} (ha : a < n) (hl : a ∈ lanes) {w : World}
    (hw : ∀ t ∈ ts, flag t.lanes a = true → t.at F sched a = w) :
    ∃ r, (w.run (N a)).1 = expand r ∧ post a r (w.run (N a)).2 = true := by
  obtain ⟨h1, h2⟩ := check_facts h hl
  obtain ⟨ts', R', h3, h4⟩ := runStages_sound ha (w := w) stages 0 ts [] lanes h2 hl
    (fun t ht hf => by rw [← hw t ht hf]; rfl) h1
  split at h4
  · rename_i t ht
    obtain ⟨h5, h6⟩ := threadOf_mem ht
    rw [h3 t h5 h6]
    exact ⟨_, rfl, h4⟩
  · simp at h4

/-! ## Runs that start in one state -/

/-- A lane of packed values is its value. -/
theorem get_pack {n a w : Nat} (hw : w ≤ 64) (ha : a < n) (f : Nat → BitVec w) :
    get w (pack (fun a => (f a).toNat) n) a = f a := by
  have hf : ∀ a, (f a).toNat < 2 ^ 64 := fun a =>
    Nat.lt_of_lt_of_le (f a).isLt (Nat.pow_le_pow_right (by omega) hw)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_get, testBit_pack (fun a _ => hf a) (by omega)]
  simp [hi, ha, BitVec.getLsbD]

/-- The word `f b` in lane `b`, for every `b`. -/
def words {w : Nat} (f : BitVec w → Word) : Nat := pack (fun a => (f (BitVec.ofNat w a)).toNat) (2 ^ w)

/-- Lane `b` of `words f` holds the word `f b`. -/
theorem get_words {w : Nat} (f : BitVec w → Word) (b : BitVec w) : get 32 (words f) b.toNat = f b := by
  rw [words, get_pack (by decide) b.isLt fun a => f (BitVec.ofNat w a)]
  simp

/-- The byte `f b` in lane `b`, for every `b`. -/
def bytes {w : Nat} (f : BitVec w → BitVec 8) : Nat := pack (fun a => (f (BitVec.ofNat w a)).toNat) (2 ^ w)

/-- Lane `b` of `bytes f` holds the byte `f b`. -/
theorem get_bytes {w : Nat} (f : BitVec w → BitVec 8) (b : BitVec w) : get 8 (bytes f) b.toNat = f b := by
  rw [bytes, get_pack (by decide) b.isLt fun a => f (BitVec.ofNat w a)]
  simp

/-- The lanes `b` with `p b`, as flags. -/
def lanesWhere {w : Nat} (p : BitVec w → Bool) : Nat :=
  pack (fun a => (BitVec.ofBool (p (BitVec.ofNat w a))).toNat) (2 ^ w)

/-- The flag of lane `b` is `p b`. -/
theorem flag_lanesWhere {w : Nat} (p : BitVec w → Bool) (b : BitVec w) : flag (lanesWhere p) b.toNat = p b := by
  rw [flag_eq_get (w := 1) (by decide), lanesWhere,
    get_pack (by decide) b.isLt fun a => BitVec.ofBool (p (BitVec.ofNat w a))]
  simp

/-- The first `L` words of `ws b` in lane `b`, for every `b`. -/
def columns {w : Nat} (ws : BitVec w → List Word) (L : Nat) : List Nat :=
  (List.range L).map fun i => words fun b => (ws b).getD i 0

/-- Lane `b` has the words of `ws b`. -/
theorem columns_at {w : Nat} (ws : BitVec w → List Word) (b : BitVec w) :
    (columns ws (ws b).length).map (get 32 · b.toNat) = ws b := by
  simp only [columns, List.map_map, Function.comp_def, get_words]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

/-- One thread with all lanes: the chip `F` with a word for each lane pushed into the TX FIFO of
machine `x.1`, for every `x` in `ws`. -/
def start (w : Nat) (F : ChipState) (ws : List (Fin 3 × (BitVec w → Word))) (p : Peer) (h : Hosts) : Thread :=
  ⟨ones (2 ^ w), ws.foldl (fun c x => c.act (some (.push x.1 (words x.2)))) (Chip.of (ones (2 ^ w)) F), p, h⟩

/-- In lane `b`, `start` is the chip `F` with that lane's words pushed. -/
theorem start_at {w : Nat} {F : ChipState} (hF : F.sms.size = numSM) (ws : List (Fin 3 × (BitVec w → Word)))
    (p : Peer) (h : Hosts) (sched : Nat → List (Nat × BitVec 20)) (b : BitVec w) :
    (start w F ws p h).at F sched b.toNat =
      ⟨ws.foldl (fun st x => push st x.1 (x.2 b)) F, p.at sched b.toNat, h.at b.toNat⟩ := by
  have key : ∀ (ws : List (Fin 3 × (BitVec w → Word))) (c : Chip) (st : ChipState), c.at F b.toNat = st →
      (ws.foldl (fun c x => c.act (some (.push x.1 (words x.2)))) c).at F b.toNat =
        ws.foldl (fun st x => push st x.1 (x.2 b)) st := by
    intro ws
    induction ws with
    | nil => intro c st h; exact h
    | cons x ws ih =>
        intro c st h
        refine ih _ _ ?_
        rw [Chip.act_at, ← h]
        show (c.at F b.toNat).hostWrite (Reg.txf x.1) (get 32 (words x.2) b.toNat) = _
        rw [get_words]
        rfl
  rw [start, Thread.at]
  simp only [key ws _ F (Chip.at_of b.isLt F hF)]

/-- **One evaluation, and a run for every `b`.** `check … = true` is something that the kernel
computes once, and it gives `P` for the run of every `b` that starts with the chip `F` and the words
`x.2 b` pushed. -/
theorem run_all {w : Nat} {N : BitVec w → Nat} {F : ChipState} (hF : F.sms.size = numSM) {ws : List (Fin 3 × (BitVec w → Word))}
    {p : Peer} {h : Hosts} {sched : BitVec w → List (Nat × BitVec 20)} {segs : List (List (Nat × Nat))}
    {P : BitVec w → List (Nat × ChipOut × BitVec 20) → World → Bool}
    (hc : check (2 ^ w) F (fun a => sched (BitVec.ofNat w a)) (fun a => N (BitVec.ofNat w a)) segs [start w F ws p h] (List.range (2 ^ w))
      (fun a => P (BitVec.ofNat w a)) = true) (b : BitVec w) {st : ChipState} {env : Env} {host : Host}
    (hst : ws.foldl (fun st x => push st x.1 (x.2 b)) F = st)
    (he : p.at (fun a => sched (BitVec.ofNat w a)) b.toNat = env) (hh : h.at b.toNat = host) :
    ∃ r, ((World.mk st env host).run (N b)).1 = expand r ∧ P b r ((World.mk st env host).run (N b)).2 = true := by
  have := check_sound hc b.isLt (List.mem_range.mpr b.isLt) (w := ⟨st, env, host⟩)
    (by intro t ht _
        obtain rfl := List.mem_singleton.mp ht
        rw [start_at hF ws p h _ b, hst, he, hh])
  simpa using this

/-- `run_all` for `runCollect`. `st b` is the state in which the run for `b` starts and `env b` its
environment. `P` gets the trace, the final chip and the final environment. -/
theorem collect_all {w : Nat} {N : BitVec w → Nat} {F : ChipState} (hF : F.sms.size = numSM) {ws : List (Fin 3 × (BitVec w → Word))}
    {p : Peer} {sched : BitVec w → List (Nat × BitVec 20)} {segs : List (List (Nat × Nat))}
    {P : BitVec w → List (Nat × ChipOut × BitVec 20) → ChipState → Env → Bool}
    (hc : check (2 ^ w) F (fun a => sched (BitVec.ofNat w a)) (fun a => N (BitVec.ofNat w a)) segs [start w F ws p .idle] (List.range (2 ^ w))
      (fun a r x => P (BitVec.ofNat w a) r x.st x.env) = true) {st : BitVec w → ChipState} {env : BitVec w → Env}
    (hst : ∀ b, ws.foldl (fun st x => push st x.1 (x.2 b)) F = st b)
    (he : ∀ b, p.at (fun a => sched (BitVec.ofNat w a)) b.toNat = env b) (b : BitVec w) :
    ∃ r, (runCollect (st b) (env b) (N b)).1 = (expand r).map (·.1) ∧
      P b r (runCollect (st b) (env b) (N b)).2.1 (runCollect (st b) (env b) (N b)).2.2 = true := by
  obtain ⟨r, h1, h2⟩ := run_all (P := fun b r x => P b r x.st x.env) hF hc b (hst b) (he b) rfl
  rw [runCollect_eq]
  exact ⟨r, congrArg (List.map (·.1)) h1, h2⟩

/-- The chip `F` with the words `ws b`, `L` of them, pushed into the TX FIFO of machine `sm` in lane
`b`. -/
def queued {w : Nat} (F : ChipState) (sm : Fin 3) (ws : BitVec w → List Word) (L : Nat) : Chip :=
  (columns ws L).foldl (fun c X => c.act (some (.push sm X))) (Chip.of (ones (2 ^ w)) F)

/-- In lane `b`, `queued` is the chip `F` with the words `ws b` pushed. -/
theorem queued_at {w : Nat} {F : ChipState} (hF : F.sms.size = numSM) (sm : Fin 3) (ws : BitVec w → List Word)
    (b : BitVec w) :
    (queued F sm ws (ws b).length).at F b.toNat = (ws b).foldl (fun st v => push st sm v) F := by
  have key : ∀ (Xs : List Nat) (c : Chip), (Xs.foldl (fun c X => c.act (some (.push sm X))) c).at F b.toNat =
      (Xs.map (get 32 · b.toNat)).foldl (fun st v => push st sm v) (c.at F b.toNat) := by
    intro Xs
    induction Xs with
    | nil => intro c; rfl
    | cons X Xs ih =>
        intro c
        rw [List.foldl_cons, ih, Chip.act_at]
        rfl
  rw [queued, key, columns_at, Chip.at_of b.isLt F hF]

/-- The threads of runs that start with the words `ws b` queued in machine `sm`, one for every
number of words in `Ls`. -/
def queues {w : Nat} (F : ChipState) (sm : Fin 3) (ws : BitVec w → List Word) (Ls : List Nat) (p : Peer) : List Thread :=
  Ls.map fun L => ⟨lanesWhere fun b => (ws b).length == L, queued F sm ws L, p, .idle⟩

/-- `run_all` for runs that start with the words `ws b`, any number of them, queued in machine `sm`. -/
theorem queue_all {w : Nat} {N : BitVec w → Nat} {F : ChipState} (hF : F.sms.size = numSM) {sm : Fin 3} {ws : BitVec w → List Word}
    {Ls : List Nat} {p : Peer} {sched : BitVec w → List (Nat × BitVec 20)} {segs : List (List (Nat × Nat))}
    {P : BitVec w → List (Nat × ChipOut × BitVec 20) → World → Bool}
    (hc : check (2 ^ w) F (fun a => sched (BitVec.ofNat w a)) (fun a => N (BitVec.ofNat w a)) segs (queues F sm ws Ls p)
      (List.range (2 ^ w)) (fun a => P (BitVec.ofNat w a)) = true)
    {env : BitVec w → Env} (he : ∀ b, p.at (fun a => sched (BitVec.ofNat w a)) b.toNat = env b) (b : BitVec w) :
    ∃ r, ((World.mk ((ws b).foldl (fun st v => push st sm v) F) (env b) .idle).run (N b)).1 = expand r ∧
      P b r ((World.mk ((ws b).foldl (fun st v => push st sm v) F) (env b) .idle).run (N b)).2 = true := by
  have := check_sound hc b.isLt (List.mem_range.mpr b.isLt)
    (w := ⟨(ws b).foldl (fun st v => push st sm v) F, env b, .idle⟩)
    (by intro t ht hl
        obtain ⟨L, -, rfl⟩ := List.mem_map.mp ht
        rw [flag_lanesWhere] at hl
        obtain rfl := eq_of_beq hl
        rw [Thread.at, queued_at hF, he b, Hosts.at])
  simpa using this

/-- The threads of a host that feeds machine `sm` the words `ws b`, one for every length in `Ls`. -/
def feeds {w : Nat} (F : ChipState) (sm : Fin 3) (ws : BitVec w → List Word) (Ls : List Nat) (p : Peer) : List Thread :=
  Ls.map fun L =>
    ⟨lanesWhere fun b => (ws b).length == L, Chip.of (ones (2 ^ w)) F, p, .feed sm (columns ws L)⟩

/-- **One evaluation, and a run of `runFeed` for every `b`.** The host feeds machine `sm` the words
`ws b`. If `check` passes, which the kernel computes once, `P` holds for the run of every `b`, as in
`run_all`. -/
theorem feed_all {w : Nat} {N : BitVec w → Nat} {F : ChipState} (hF : F.sms.size = numSM) {sm : Fin 3} {ws : BitVec w → List Word}
    {Ls : List Nat} {p : Peer} {sched : BitVec w → List (Nat × BitVec 20)} {segs : List (List (Nat × Nat))}
    {P : BitVec w → List (Nat × ChipOut × BitVec 20) → ChipState → Env → Bool}
    (hc : check (2 ^ w) F (fun a => sched (BitVec.ofNat w a)) (fun a => N (BitVec.ofNat w a)) segs (feeds F sm ws Ls p)
      (List.range (2 ^ w)) (fun a r x => P (BitVec.ofNat w a) r x.st x.env) = true)
    {env : BitVec w → Env} (he : ∀ b, p.at (fun a => sched (BitVec.ofNat w a)) b.toNat = env b) (b : BitVec w) :
    ∃ r, (World.mk F (env b) (.feed sm (ws b))).run (N b) = (expand r,
        ⟨(runFeed F sm (ws b) (env b) (N b)).2.1, (runFeed F sm (ws b) (env b) (N b)).2.2,
          ((World.mk F (env b) (.feed sm (ws b))).run (N b)).2.host⟩) ∧
      (runFeed F sm (ws b) (env b) (N b)).1 = (expand r).map (·.1) ∧
      P b r (runFeed F sm (ws b) (env b) (N b)).2.1 (runFeed F sm (ws b) (env b) (N b)).2.2 = true := by
  obtain ⟨r, h1, h2⟩ := check_sound hc b.isLt (List.mem_range.mpr b.isLt) (w := ⟨F, env b, .feed sm (ws b)⟩)
    (by intro t ht hl
        obtain ⟨L, -, rfl⟩ := List.mem_map.mp ht
        rw [flag_lanesWhere] at hl
        obtain rfl := eq_of_beq hl
        rw [Thread.at, Chip.at_of b.isLt F hF, he b, Hosts.at, columns_at])
  have hb : BitVec.ofNat w b.toNat = b := by simp
  simp only [hb] at h1 h2
  rw [runFeed_eq]
  refine ⟨r, ?_, congrArg (List.map (·.1)) h1, h2⟩
  rw [← h1]

/-- `run_all` for a host that does given operations at given cycles (`runOps`). -/
theorem ops_all {w : Nat} {N : BitVec w → Nat} {F : ChipState} (hF : F.sms.size = numSM) {ws : List (Fin 3 × (BitVec w → Word))}
    {l : List (Nat × HostAct)} {p : Peer} {sched : BitVec w → List (Nat × BitVec 20)} {segs : List (List (Nat × Nat))}
    {P : BitVec w → List (Nat × ChipOut × BitVec 20) → ChipState → Env → Bool}
    (hc : check (2 ^ w) F (fun a => sched (BitVec.ofNat w a)) (fun a => N (BitVec.ofNat w a)) segs [start w F ws p (.ops l)]
      (List.range (2 ^ w)) (fun a r x => P (BitVec.ofNat w a) r x.st x.env) = true)
    {st : BitVec w → ChipState} {env : BitVec w → Env} {ops : BitVec w → List (Nat × HostOp)}
    (hst : ∀ b, ws.foldl (fun st x => push st x.1 (x.2 b)) F = st b)
    (he : ∀ b, p.at (fun a => sched (BitVec.ofNat w a)) b.toNat = env b)
    (hl : ∀ b, (l.map fun x => (x.1, x.2.at b.toNat)) = ops b) (b : BitVec w) :
    ∃ r, (runOps (st b) (env b) (N b) (ops b)).1 = (expand r).map (·.1) ∧
      P b r (runOps (st b) (env b) (N b) (ops b)).2.1 (runOps (st b) (env b) (N b) (ops b)).2.2 = true := by
  obtain ⟨r, h1, h2⟩ := run_all (P := fun b r x => P b r x.st x.env) hF hc b (hst b) (he b)
    (show (Hosts.ops l).at b.toNat = .ops (ops b) by rw [Hosts.at, hl])
  rw [runOps_eq]
  exact ⟨r, congrArg (List.map (·.1)) h1, h2⟩

/-- One stage of `N` cycles with every pad high from outside, or with nothing outside at all. -/
def still (w N : Nat) : List (List (Nat × Nat)) := [[(N, rep (ones (2 ^ w)) (BitVec.allOnes 20))]]

/-- Switching machines on without restarting them changes nothing but which are on. -/
theorem enable_eq {st : ChipState} (h : st.sms.size = numSM) (mask : Fin 16) :
    enable st mask = { st with enabled := BitVec.ofNat 4 mask } := by
  have hm : ∀ m : Fin 16, (BitVec.ofNat 32 m).extractLsb' 0 4 = BitVec.ofNat 4 m ∧
      ∀ i, i < 3 → ((BitVec.ofNat 32 m).extractLsb' 4 4).getLsbD i = false ∧
        ((BitVec.ofNat 32 m).extractLsb' 8 4).getLsbD i = false := by decide
  have h3 : ∀ e : BitVec 4, ∀ i, i < 3 → ({ st with enabled := e } : ChipState).setSM i
      (({ st with enabled := e } : ChipState).sm i) = { st with enabled := e } := fun e i hi =>
    setSM_same _ i (by rw [h]; exact hi)
  simp only [enable, ChipState.hostWrite, ite_true, (hm mask).1]
  rw [show List.range numSM = [0, 1, 2] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, ((hm mask).2 0 (by decide)).1, ((hm mask).2 0 (by decide)).2,
    ((hm mask).2 1 (by decide)).1, ((hm mask).2 1 (by decide)).2, ((hm mask).2 2 (by decide)).1,
    ((hm mask).2 2 (by decide)).2, Bool.false_eq_true, ite_false, h3 _ 0 (by decide), h3 _ 1 (by decide),
    h3 _ 2 (by decide)]

/-- What a push into a TX FIFO does, with and without room. -/
theorem push_eq (st : ChipState) (sm : Fin 3) (v : Word) : push st sm v =
    if (st.sm sm).tx.isFull then st.setSM sm { st.sm sm with txOver := true }
    else st.setSM sm { st.sm sm with tx := (st.sm sm).tx.push v } := by
  match sm with
  | 0 | 1 | 2 =>
    simp [push, ChipState.hostWrite, Reg.txf, Reg.ctrl, Reg.fdebug, Reg.irq, Reg.irqForce, Reg.gpioOeInv,
      Reg.gpioOutInv, Reg.gpioInInv]

/-- A push and switching machines on can be done in either order. -/
theorem enable_push {st : ChipState} (h : st.sms.size = numSM) (sm : Fin 3) (v : Word) (mask : Fin 16) :
    enable (push st sm v) mask = push (enable st mask) sm v := by
  have h2 : (push st sm v).sms.size = numSM := by
    rw [push_eq]; split <;> simp [ChipState.setSM, h]
  have e : ({ st with enabled := BitVec.ofNat 4 mask } : ChipState).sm sm = st.sm sm := rfl
  rw [enable_eq h2, enable_eq h, push_eq, push_eq, e]
  by_cases hf : (st.sm sm).tx.isFull = true
  · simp only [hf, ite_true]; rfl
  · simp only [hf]; rfl

/-- Something holds for every byte if it holds in the four cases of its two high bits. -/
theorem forall_byte {p : BitVec 8 → Prop} (h0 : ∀ b : BitVec 6, p (0#2 ++ b)) (h1 : ∀ b : BitVec 6, p (1#2 ++ b))
    (h2 : ∀ b : BitVec 6, p (2#2 ++ b)) (h3 : ∀ b : BitVec 6, p (3#2 ++ b)) (v : BitVec 8) : p v := by
  have hv : ∀ v : BitVec 8, v = v.extractLsb' 6 2 ++ v.extractLsb' 0 6 := by decide +kernel
  have h : ∀ hi : BitVec 2, hi = 0#2 ∨ hi = 1#2 ∨ hi = 2#2 ∨ hi = 3#2 := by decide
  rw [hv v]
  rcases h (v.extractLsb' 6 2) with h | h | h | h <;> rw [h]
  · exact h0 _
  · exact h1 _
  · exact h2 _
  · exact h3 _

end Corollary.Lanes
