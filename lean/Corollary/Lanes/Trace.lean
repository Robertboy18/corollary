import Corollary.Lanes.Check

/-!
# Compact traces

A trace over thousands of cycles is mostly the same level again and again. So we keep it as a short
list of runs `(k, x)`, `k` cycles with the value `x`, and `expand` writes it out. The protocol
theorems apply functions to the whole trace, such as "the data at each rising edge of the clock".
The lemmas here say how to get the same answer from the short list.
-/

namespace Corollary.Lanes

open Corollary.Proofs

/-- Apply `f` to the value of every run. -/
def mapRuns {α β : Type _} (f : α → β) (r : List (Nat × α)) : List (Nat × β) := r.map fun x => (x.1, f x.2)

/-- Applying a function to every cycle is applying it to every run. -/
theorem map_expand {α β : Type _} (f : α → β) (r : List (Nat × α)) : (expand r).map f = expand (mapRuns f r) := by
  simp [expand, mapRuns, List.map_flatMap, List.flatMap_map]

/-- No runs, no cycles. -/
@[simp] theorem expand_nil {α : Type _} : expand ([] : List (Nat × α)) = [] := rfl

/-- The first run comes first. -/
@[simp] theorem expand_cons {α : Type _} (x : Nat × α) (r : List (Nat × α)) :
    expand (x :: r) = List.replicate x.1 x.2 ++ expand r := rfl

/-- Two lists of runs, one after the other. -/
theorem expand_append {α : Type _} (r s : List (Nat × α)) : expand (r ++ s) = expand r ++ expand s := by
  simp [expand]

/-- The length of the trace is the number of cycles in the runs. -/
theorem length_expand {α : Type _} (r : List (Nat × α)) : (expand r).length = cycles r := by
  induction r with
  | nil => rfl
  | cons x r ih => simp [cycles, ih]

/-- Neighbours with the same value joined, and empty runs dropped. -/
def squash {α : Type _} [DecidableEq α] : List (Nat × α) → List (Nat × α)
  | [] => []
  | (0, _) :: r => squash r
  | (k + 1, x) :: r =>
      match squash r with
      | [] => [(k + 1, x)]
      | (j, y) :: s => if x = y then (k + 1 + j, y) :: s else (k + 1, x) :: (j, y) :: s

/-- `squash` doesn't change the trace. -/
theorem expand_squash {α : Type _} [DecidableEq α] : ∀ r : List (Nat × α), expand (squash r) = expand r
  | [] => rfl
  | (0, _) :: r => by simp [squash, expand_squash r]
  | (k + 1, x) :: r => by
      have ih := expand_squash r
      rw [squash]
      split
      · rename_i h; rw [h] at ih; simp [← ih]
      · rename_i j y s h
        rw [h] at ih
        split
        · rename_i hxy; subst hxy
          rw [expand_cons, expand_cons, ← ih, expand_cons, ← List.append_assoc, List.replicate_append_replicate]
        · rw [expand_cons, ih, ← expand_cons]

/-- Two traces are equal if their runs are equal after `squash`. -/
theorem expand_congr {α : Type _} [DecidableEq α] {r s : List (Nat × α)} (h : squash r = squash s) :
    expand r = expand s := by
  rw [← expand_squash r, h, expand_squash s]

/-- The level of a pin. -/
def pinOf (pin : Nat) (o : ChipOut) : Bool := if pin < 8 then o.uioOut.getLsbD pin else o.uoOut.getLsbD (pin - 8)

/-- The trace of a pin, from the runs. -/
theorem pinTrace_expand (r : List (Nat × ChipOut × BitVec 20)) (pin : Nat) :
    pinTrace ((expand r).map (·.1)) pin = expand (mapRuns (fun x => pinOf pin x.1) r) := by
  rw [← map_expand, pinTrace, List.map_map]
  rfl

/-- `sampleAtEdges`, on runs. -/
def edgesOf {α : Type _} (level : Bool) (clock data : α → Bool) : List (Nat × α) → Bool → List Bool
  | [], _ => []
  | (0, _) :: r, prev => edgesOf level clock data r prev
  | (_ + 1, x) :: r, prev =>
      if clock x = level ∧ prev ≠ level then data x :: edgesOf level clock data r (clock x)
      else edgesOf level clock data r (clock x)

/-- Any function that takes `data` at the edges of `clock`, cycle by cycle, gives what `edgesOf`
gives. -/
theorem edgesOf_run {α : Type _} {level : Bool} {clock data : α → Bool} {r : List (Nat × α)}
    {go : List Bool → List Bool → Bool → List Bool}
    (h0 : ∀ prev, go [] [] prev = [])
    (h1 : ∀ c cs x xs prev, go (c :: cs) (x :: xs) prev = (if c = level ∧ prev ≠ level then [x] else []) ++ go cs xs c) :
    ∀ prev, go (expand (mapRuns clock r)) (expand (mapRuns data r)) prev = edgesOf level clock data r prev := by
  induction r with
  | nil => intro prev; simp [mapRuns, edgesOf, h0]
  | cons x r ih =>
      obtain ⟨k, x⟩ := x
      have run : ∀ k prev, go (List.replicate k (clock x) ++ expand (mapRuns clock r))
          (List.replicate k (data x) ++ expand (mapRuns data r)) prev = edgesOf level clock data ((k, x) :: r) prev := by
        intro k
        induction k with
        | zero => intro prev; simp [edgesOf, ih]
        | succ k ihk =>
            intro prev
            rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append, h1, ihk]
            cases k <;> simp only [edgesOf] <;> cases clock x <;> cases prev <;> cases level <;> simp
      exact run k

/-- Reading `data` at the rising edges of `clock` can be done run by run (`edgesOf`) instead of
cycle by cycle. -/
theorem sampleAtRises_expand {α : Type _} (clock data : α → Bool) (r : List (Nat × α)) :
    sampleAtRises (expand (mapRuns clock r)) (expand (mapRuns data r)) = edgesOf true clock data r false := by
  apply edgesOf_run (go := sampleAtRises.go)
  · intro prev; simp [sampleAtRises.go]
  · intro c cs x xs prev; rw [sampleAtRises.go]

/-- The level of `data` before every rise of `clock`, on runs. `pc` and `px` are the levels of
`clock` and `data` before `r`. -/
def beforeRises {α : Type _} (clock data : α → Bool) : List (Nat × α) → Bool → Bool → List Bool
  | [], _, _ => []
  | (0, _) :: r, pc, px => beforeRises clock data r pc px
  | (_ + 1, x) :: r, pc, px =>
      if clock x ∧ ¬pc then px :: beforeRises clock data r (clock x) (data x)
      else beforeRises clock data r (clock x) (data x)

/-- Any function that takes `data` before the rises of `clock`, cycle by cycle, gives what
`beforeRises` gives. -/
theorem beforeRises_run {α : Type _} {clock data : α → Bool} {r : List (Nat × α)}
    {go : List Bool → List Bool → Bool → Bool → List Bool} (h0 : ∀ pc px, go [] [] pc px = [])
    (h1 : ∀ c cs x xs pc px, go (c :: cs) (x :: xs) pc px = (if c ∧ ¬pc then [px] else []) ++ go cs xs c x) :
    ∀ pc px, go (expand (mapRuns clock r)) (expand (mapRuns data r)) pc px = beforeRises clock data r pc px := by
  induction r with
  | nil => intro pc px; simp [mapRuns, beforeRises, h0]
  | cons x r ih =>
      obtain ⟨k, x⟩ := x
      have run : ∀ k pc px, go (List.replicate k (clock x) ++ expand (mapRuns clock r))
          (List.replicate k (data x) ++ expand (mapRuns data r)) pc px =
            beforeRises clock data ((k, x) :: r) pc px := by
        intro k
        induction k with
        | zero => intro pc px; simp [beforeRises, ih]
        | succ k ihk =>
            intro pc px
            rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append, h1, ihk]
            cases k <;> simp only [beforeRises] <;> cases clock x <;> cases pc <;> simp
      exact run k

/-- The trace backwards is the runs backwards. -/
theorem reverse_expand {α : Type _} (r : List (Nat × α)) : (expand r).reverse = expand r.reverse := by
  induction r with
  | nil => rfl
  | cons x r ih => rw [expand_cons, List.reverse_append, ih, List.reverse_replicate, List.reverse_cons, expand_append]; simp

/-- The last value of the trace, from the runs. -/
theorem getLast?_expand {α : Type _} (r : List (Nat × α)) : (expand r).getLast? = (expand r.reverse).head? := by
  rw [List.getLast?_eq_head?_reverse, reverse_expand]

/-- Whether `f` holds for every value and the one before it. `v` is the one before `r`. -/
def stepsOf {α : Type _} (f : α → α → Bool) : α → List (Nat × α) → Bool
  | _, [] => true
  | v, (0, _) :: r => stepsOf f v r
  | v, (_ + 1, x) :: r => f v x && stepsOf f x r

/-- Testing `f` between neighbours, cycle by cycle, is `stepsOf` on the runs, if `f` holds for a
value and itself. -/
theorem stepsOf_expand {α : Type _} {f : α → α → Bool} (hf : ∀ x, f x x = true) : ∀ (r : List (Nat × α)) (v : α),
    ((v :: expand r).zip (expand r)).all (fun x => f x.1 x.2) = stepsOf f v r
  | [], _ => rfl
  | (0, x) :: r, v => by simpa [stepsOf] using stepsOf_expand hf r v
  | (k + 1, x) :: r, v => by
      have run : ∀ k v, ((v :: (List.replicate (k + 1) x ++ expand r)).zip (List.replicate (k + 1) x ++ expand r)).all
          (fun x => f x.1 x.2) = (f v x && stepsOf f x r) := by
        intro k
        induction k with
        | zero => intro v; simp [← stepsOf_expand hf r x]
        | succ k ih =>
            intro v
            rw [List.replicate_succ, List.cons_append, List.zip_cons_cons, List.all_cons, ih x, hf, Bool.true_and]
      exact run k v

end Corollary.Lanes
