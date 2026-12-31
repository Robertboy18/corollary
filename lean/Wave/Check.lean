import Wave.Drawing

/-!
# Checking a waveform

`Drawing.check` turns a drawing into rows (`Wave.Run`), column by column, puts the words for the TX
FIFOs into the lanes and runs the chip. The answer is yes or no, and Lean's kernel can evaluate it.
Most of this file is about how the rows and the drawing belong together. A free input becomes a free
bit for each clock, and what a row demands of the outputs is what is drawn. `Wave.Sound` puts these
lemmas together.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs

/-! ## Rows -/

/-- An input cell as a level. Bit `k` is for a free one. -/
def Cell.level (k : Nat) : Cell → Level
  | .low => .const false
  | .high | .float => .const true
  | .free => .bit k false
  | .bit i inv => .bit i inv

/-- The level of pin `p` in a column whose input cells are `hs`. The free ones get the bits from `k`
on, by their position. -/
def heard (p : Nat) : Nat → List (Nat × Cell) → Level
  | _, [] => .const true
  | k, x :: hs => if x.1 = p then x.2.level k else heard p (k + 1) hs

/-- What an output cell demands of the bits of `outBits`. -/
def Cell.demands (s : Side) (p : Nat) (x : Cell) : List (Nat × Level) :=
  match x with
  | .free => []
  | .float => [(15 + p, .const false)]
  | .low => (p, .const false) :: if p < 8 then [(15 + p, .const true)] else []
  | .high => if s = .pulls then [(15 + p, .const false)] else (p, .const true) :: if p < 8 then [(15 + p, .const true)] else []
  | .bit i inv =>
      if s = .pulls then [(p, .const false), (15 + p, .bit i (!inv))]
      else (p, .bit i inv) :: if p < 8 then [(15 + p, .const true)] else []

/-- Pins 0 to 7 can do everything. Pins 8 to 14 are always driven. -/
def Cell.fine (s : Side) (p : Nat) (x : Cell) : Bool := decide (p < 8) || (decide (p < 15) && decide (s = .drives) && decide (x ≠ .float))

/-- The cell needs no payload bit from `k` on. -/
def Cell.below (k : Nat) : Cell → Bool
  | .bit i _ => decide (i < k)
  | _ => true

/-- The demand on bit `i`, the first one if there are several. -/
def look (D : List (Nat × Level)) (i : Nat) : Level :=
  match D.find? (·.1 = i) with
  | some x => x.2
  | none => .const false

/-- The bits something is demanded of. -/
def maskOf (D : List (Nat × Level)) : BitVec 23 := D.foldl (fun m x => m ||| 1#23 <<< x.1) 0

/-- No bit gets two different demands. -/
def consistent (D : List (Nat × Level)) : Bool := D.all fun x => decide (x.1 < 23) && decide (look D x.1 = x.2)

/-- One row: the input cells `hs`, whose free bits start at `k`, and the demands `D`. -/
def rowAt (u k : Nat) (hs : List (Nat × Cell)) (D : List (Nat × Level)) : Row :=
  { ext := spread u 20 fun p => heard p k hs, mask := maskOf D, want := spread u 23 (look D) }

/-- Whether an input is free in this column. -/
def hasFree (hs : List (Nat × Cell)) : Bool := hs.any fun x => decide (x.2 = .free)

/-- `m` clocks of one column: one row, or a row per clock when an input is free. -/
def segment (u k m : Nat) (hs : List (Nat × Cell)) (D : List (Nat × Level)) : List (Nat × Row) :=
  if hasFree hs then (List.range m).map fun j => (1, rowAt u (k + hs.length * j) hs D) else [(m, rowAt u k hs D)]

/-- The free bits of `m` clocks of one column. -/
def used (m : Nat) (hs : List (Nat × Cell)) : Nat := if hasFree hs then hs.length * m else 0

/-- `l` without its first `8 * k` elements. The kernel keeps what it has computed, so from one `k`
it is only one step to the next. -/
def skip {α : Type _} (l : List α) : Nat → List α
  | 0 => l
  | k + 1 => (skip l k).drop 8

/-- `skip l k` is `l` without its first `8 * k` elements. -/
theorem skip_eq {α : Type _} (l : List α) (k : Nat) : skip l k = l.drop (8 * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [skip, ih, List.drop_drop, Nat.mul_succ]

/-- The cell of a line in column `c`, as `Line.cell` has it, but a late column costs the kernel no
more than an early one. -/
def Line.cellAt (l : Line) (c : Nat) : Cell := force (c / 8) fun k => (skip l.cells k).getD (c % 8) .free

/-- `Line.cellAt` gives the same cell as `Line.cell`. -/
theorem Line.cellAt_eq (l : Line) (c : Nat) : l.cellAt c = l.cell c := by
  rw [Line.cellAt, force_eq, skip_eq, Line.cell, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.div_add_mod]

namespace Drawing

/-- The input cells in column `c`. -/
def insAt (d : Drawing) (c : Nat) : List (Nat × Cell) := (d.lines.filter fun l => l.side = .hears).map fun l => (l.pin, l.cellAt c)

/-- The output cells in column `c`. -/
def outsAt (d : Drawing) (c : Nat) : List (Side × Nat × Cell) :=
  (d.lines.filter fun l => l.side ≠ .hears).map fun l => (l.side, l.pin, l.cellAt c)

/-- Every input line has its cell in the column. -/
theorem mem_insAt {d : Drawing} {l : Line} (hl : l ∈ d.lines) (hs : l.side = .hears) (c : Nat) : (l.pin, l.cell c) ∈ d.insAt c :=
  List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simpa using hs⟩, by rw [l.cellAt_eq]⟩

/-- Every output line has its cell in the column. -/
theorem mem_outsAt {d : Drawing} {l : Line} (hl : l ∈ d.lines) (hs : l.side ≠ .hears) (c : Nat) : (l.side, l.pin, l.cell c) ∈ d.outsAt c :=
  List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simpa using hs⟩, by rw [l.cellAt_eq]⟩

/-- What column `c` demands of the outputs. -/
def demandsAt (d : Drawing) (c : Nat) : List (Nat × Level) := (d.outsAt c).flatMap fun x => x.2.2.demands x.1 x.2.1

/-- The columns with their clocks. -/
def segments (d : Drawing) (gap : Nat → Nat) : List (Nat × Nat) := (List.range d.width).map fun c => (d.len gap c, c)

/-- The rows of the columns `sg`. Their free bits start at `k`. -/
def rowsFrom (d : Drawing) (u : Nat) : Nat → List (Nat × Nat) → List (Nat × Row)
  | _, [] => []
  | k, x :: sg => segment u k x.1 (d.insAt x.2) (d.demandsAt x.2) ++ d.rowsFrom u (k + used x.1 (d.insAt x.2)) sg

/-- The number of bits after the columns `sg`, `k` before them. -/
def bitsFrom (d : Drawing) : Nat → List (Nat × Nat) → Nat
  | k, [] => k
  | k, x :: sg => d.bitsFrom (k + used x.1 (d.insAt x.2)) sg

/-- The rows of the columns `cs` with every break as short as it can be, and a mark on the
breaks. -/
def markedFrom (d : Drawing) (u : Nat) : Nat → List Nat → List (Nat × Bool × Row)
  | _, [] => []
  | k, c :: cs =>
      ((segment u k (d.len (fun _ => 0) c) (d.insAt c) (d.demandsAt c)).map fun x => (x.1, decide (c ∈ d.breaks), x.2)) ++
        d.markedFrom u (k + used (d.len (fun _ => 0) c) (d.insAt c)) cs

/-! The kernel remembers the value of every term that it has met. So it works out equal columns only
once if they are the same term, with the cells in normal form and the number of the first free bit
as a numeral. `rowsFast` and `markedFast` see to that. -/

/-- `k x` with the cell in normal form. -/
def _root_.Wave.Cell.norm {β : Type _} (x : Cell) (k : Cell → β) : β :=
  match x with
  | .bit i inv => force i fun i => forceBool inv fun inv => k (.bit i inv)
  | .low => k .low
  | .high => k .high
  | .float => k .float
  | .free => k .free

/-- `k x` with the level in normal form. -/
def _root_.Wave.Level.norm {β : Type _} (x : Level) (k : Level → β) : β :=
  match x with
  | .bit i inv => force i fun i => forceBool inv fun inv => k (.bit i inv)
  | .const b => forceBool b fun b => k (.const b)

/-- `k l` with the list, its numbers and the rest of its entries in normal form. -/
def normList {α β : Type _} (norm : α → (α → β) → β) : List (Nat × α) → (List (Nat × α) → β) → β
  | [], k => k []
  | x :: l, k => force x.1 fun p => norm x.2 fun y => normList norm l fun l => k ((p, y) :: l)

/-- The normal form of a list is the same list. -/
theorem normList_eq {α β : Type _} {norm : α → (α → β) → β} (h : ∀ x k, norm x k = k x) : ∀ (l : List (Nat × α)) (k : List (Nat × α) → β),
    normList norm l k = k l
  | [], _ => rfl
  | x :: l, k => by rw [normList, force_eq, h, normList_eq h l]

/-- The normal form of a cell is the same cell. -/
theorem cell_norm {β : Type _} (x : Cell) (k : Cell → β) : x.norm k = k x := by cases x <;> simp [Cell.norm]

/-- The normal form of a level is the same level. -/
theorem level_norm {β : Type _} (x : Level) (k : Level → β) : x.norm k = k x := by cases x <;> simp [Level.norm]

/-- The same rows as `rowsFrom`, in a form that Lean's kernel evaluates quickly. -/
def rowsFast (d : Drawing) (u : Nat) : Nat → List (Nat × Nat) → List (Nat × Row)
  | _, [] => []
  | k, x :: sg => normList Cell.norm (d.insAt x.2) fun hs => normList Level.norm (d.demandsAt x.2) fun D =>
      segment u k x.1 hs D ++ force (k + used x.1 hs) fun k => d.rowsFast u k sg

/-- The same rows as `markedFrom`, in a form that Lean's kernel evaluates quickly. -/
def markedFast (d : Drawing) (u : Nat) : Nat → List Nat → List (Nat × Bool × Row)
  | _, [] => []
  | k, c :: cs => normList Cell.norm (d.insAt c) fun hs => normList Level.norm (d.demandsAt c) fun D =>
      ((segment u k (d.len (fun _ => 0) c) hs D).map fun x => (x.1, decide (c ∈ d.breaks), x.2)) ++
        force (k + used (d.len (fun _ => 0) c) hs) fun k => d.markedFast u k cs

/-- `rowsFast` gives the rows of `rowsFrom`. -/
theorem rowsFast_eq (d : Drawing) (u : Nat) : ∀ (sg : List (Nat × Nat)) (k : Nat), d.rowsFast u k sg = d.rowsFrom u k sg
  | [], _ => rfl
  | x :: sg, k => by rw [rowsFast, rowsFrom, normList_eq cell_norm, normList_eq level_norm, force_eq, d.rowsFast_eq u sg]

/-- `markedFast` gives the rows of `markedFrom`. -/
theorem markedFast_eq (d : Drawing) (u : Nat) : ∀ (cs : List Nat) (k : Nat), d.markedFast u k cs = d.markedFrom u k cs
  | [], _ => rfl
  | c :: cs, k => by rw [markedFast, markedFrom, normList_eq cell_norm, normList_eq level_norm, force_eq, d.markedFast_eq u cs]

/-- A column whose cells are possible on their pins, use only payload bits below `P` and don't
contradict each other. A break has no free input. -/
def okAt (d : Drawing) (P c : Nat) : Bool :=
  ((d.insAt c).all fun x => x.2.below P) && ((d.outsAt c).all fun x => x.2.2.fine x.1 x.2.1 && x.2.2.below P) &&
    consistent (d.demandsAt c) && (!decide (c ∈ d.breaks) || !hasFree (d.insAt c))

end Drawing

/-- A cell that needs only the bits below `P` needs only those below any larger number. -/
theorem Cell.below_mono {P K : Nat} (h : P ≤ K) {x : Cell} (hx : x.below P = true) : x.below K = true := by
  cases x with
  | bit i inv => simp only [Cell.below, decide_eq_true_eq] at hx ⊢; omega
  | _ => rfl

/-- A column that passes its checks with the payload bits below `P` passes them with those below any
larger number. -/
theorem Drawing.okAt_mono {d : Drawing} {P K c : Nat} (h : P ≤ K) (hc : d.okAt P c = true) : d.okAt K c = true := by
  simp only [Drawing.okAt, Bool.and_eq_true, List.all_eq_true] at hc ⊢
  exact ⟨⟨⟨fun x hx => Cell.below_mono h (hc.1.1.1 x hx), fun x hx => ⟨(hc.1.1.2 x hx).1, Cell.below_mono h (hc.1.1.2 x hx).2⟩⟩, hc.1.2⟩, hc.2⟩

/-- In a column that passes its checks with the payload bits below `P`, every cell needs only these
bits. -/
theorem Drawing.cell_below {d : Drawing} {P c : Nat} (h : d.okAt P c = true) {l : Line} (hl : l ∈ d.lines) : (l.cell c).below P = true := by
  simp only [Drawing.okAt, Bool.and_eq_true] at h
  by_cases hs : l.side = .hears
  · exact List.all_eq_true.mp h.1.1.1 _ (d.mem_insAt hl hs c)
  · have := List.all_eq_true.mp h.1.1.2 _ (d.mem_outsAt hl hs c)
    rw [Bool.and_eq_true] at this
    exact this.2

/-- What the outputs have to show in a column depends only on the payload bits below `P`. -/
theorem Drawing.shown_congr {d : Drawing} {P c : Nat} (h : d.okAt P c = true) {β β' : Nat → Bool} (hβ : ∀ i, i < P → β' i = β i) {o : ChipOut}
    (hs : d.Shown β' c o) : d.Shown β c o := fun l hl hne => by
  have h1 := hs l hl hne
  have h2 := d.cell_below h hl
  cases hx : l.cell c with
  | bit i inv =>
      rw [hx] at h1 h2
      have := hβ i (by simpa [Cell.below] using h2)
      simpa only [Cell.Shown, this] using h1
  | _ => rw [hx] at h1; exact h1

/-- What the inputs may be in a column depends only on the payload bits below `P`. -/
theorem Drawing.allows_congr {d : Drawing} {P c : Nat} (h : d.okAt P c = true) {β β' : Nat → Bool} (hβ : ∀ i, i < P → β' i = β i) {v : BitVec 20}
    (hv : d.Allows β c v) : d.Allows β' c v := ⟨fun l hl hs => by
  have h1 := hv.1 l hl hs
  have h2 := d.cell_below h hl
  cases hx : l.cell c with
  | bit i inv =>
      rw [hx] at h1 h2
      have := hβ i (by simpa [Cell.below] using h2)
      simpa only [Cell.Allows, this] using h1
  | _ => rw [hx] at h1; exact h1, hv.2⟩

/-! ## Free inputs -/

/-- `Q c j` for every clock `j` of every column `c`, the first clock being `t`. -/
def AlongC (Q : Nat → Nat → Prop) : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | x :: sg, t => (∀ j, t ≤ j → j < t + x.1 → Q x.2 j) ∧ AlongC Q sg (t + x.1)

/-- If `Q` holds along the columns and `Q'` follows from it, then `Q'` holds along them too. -/
theorem AlongC.mono {Q Q' : Nat → Nat → Prop} : ∀ {sg : List (Nat × Nat)} {t : Nat}, AlongC Q sg t → (∀ x ∈ sg, ∀ j, Q x.2 j → Q' x.2 j) → AlongC Q' sg t
  | [], _, _, _ => trivial
  | x :: _, _, h, hq => ⟨fun j h1 h2 => hq x List.mem_cons_self j (h.1 j h1 h2), h.2.mono fun y hy => hq y (List.mem_cons_of_mem _ hy)⟩

/-- `Along` holds for two lists of rows in a row if it holds for the first one, and for the second
one from where the first ends. -/
theorem Along.append {P : Row → Nat → Prop} : ∀ {a b : List (Nat × Row)} {t : Nat},
    Along P (a ++ b) t ↔ Along P a t ∧ Along P b (t + total a)
  | [], b, t => by simp [Along, total]
  | x :: a, b, t => by
      rw [List.cons_append]
      simp only [Along, Along.append (a := a), and_assoc]
      rw [show t + x.1 + total a = t + total (x :: a) by simp only [total, List.foldr_cons]; omega]

/-- For rows of one clock each, `Along` says that `P` holds for every row in its clock. -/
theorem along_range {P : Row → Nat → Prop} (f : Nat → Row) : ∀ (m s t : Nat),
    Along P ((List.range' s m).map fun j => (1, f j)) t ↔ ∀ j, j < m → P (f (s + j)) (t + j)
  | 0, s, t => by simp [Along]
  | m + 1, s, t => by
      rw [List.range'_succ, List.map_cons]
      simp only [Along, along_range f m]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        cases j with
        | zero => exact h1 t (Nat.le_refl _) (by omega)
        | succ j => rw [show s + (j + 1) = s + 1 + j by omega, show t + (j + 1) = t + 1 + j by omega]; exact h2 j (by omega)
      · intro h
        refine ⟨fun j h1 h2 => ?_, fun j hj => ?_⟩
        · obtain rfl : j = t := by omega
          exact h 0 (by omega)
        · rw [show s + 1 + j = s + (j + 1) by omega, show t + 1 + j = t + (j + 1) by omega]; exact h (j + 1) (by omega)

/-- The rows of a segment take its `m` clocks. -/
theorem total_segment (u k m : Nat) (hs : List (Nat × Cell)) (D : List (Nat × Level)) : total (segment u k m hs D) = m := by
  unfold segment
  split
  · have key : ∀ (f : Nat → Row) (l : List Nat), total (l.map fun j => (1, f j)) = l.length := by
      intro f l
      induction l with
      | nil => rfl
      | cons x l ih => simp only [total, List.map_cons, List.foldr_cons, List.length_cons] at ih ⊢; omega
    rw [key fun j => rowAt u (k + hs.length * j) hs D, List.length_range]
  · simp [total]

/-- The level of a pin needs no bits but those of the payload and of this column. -/
theorem heard_below {p P K : Nat} (hP : P ≤ K) : ∀ {hs : List (Nat × Cell)} {k : Nat}, (hs.all fun x => x.2.below P) = true →
    (hasFree hs = true → k + hs.length ≤ K) → (heard p k hs).below K = true
  | [], _, _, _ => rfl
  | x :: hs, k, h, hf => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [hasFree, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.length_cons] at hf
      rw [heard]
      split
      · cases hx : x.2 with
        | free => have := hf (.inl hx); simp [Cell.level, Level.below]; omega
        | bit i inv => have := h.1; rw [hx] at this; simp [Cell.level, Level.below, Cell.below] at this ⊢; omega
        | _ => rfl
      · exact heard_below hP h.2 fun h2 => by have := hf (.inr h2); omega

/-- When the free bits are read off the input, the levels of a column are the input. -/
theorem heard_at {β β' : Nat → Bool} {v : BitVec 20} {p P : Nat} (hP : ∀ i, i < P → β' i = β i) : ∀ {hs : List (Nat × Cell)} {k : Nat},
    (hs.all fun x => x.2.below P) = true → (∀ x ∈ hs, x.2.Allows β (v.getLsbD x.1)) →
    (∀ i (h : i < hs.length), hs[i].2 = .free → β' (k + i) = v.getLsbD hs[i].1) → ((∀ x ∈ hs, x.1 ≠ p) → v.getLsbD p = true) →
    (heard p k hs).at β' = v.getLsbD p
  | [], _, _, _, _, h => (h (by simp)).symm
  | x :: hs, k, hb, ha, hf, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hb
      rw [heard]
      split
      · rename_i hp
        subst hp
        have h1 := ha x List.mem_cons_self
        cases hx : x.2 with
        | free => have := hf 0 (by simp) hx; simpa [Cell.level, Level.at] using this
        | bit i inv =>
            rw [hx] at h1
            have h2 := hb.1
            rw [hx] at h2
            simp only [Cell.below, decide_eq_true_eq] at h2
            simp only [Cell.level, Level.at, hP i h2]
            exact h1.symm
        | low | high | float => rw [hx] at h1; exact h1.symm
      · rename_i hp
        refine heard_at hP hb.2 (fun y hy => ha y (List.mem_cons_of_mem _ hy)) (fun i hi he => ?_) fun hn => h fun y hy => ?_
        · have := hf (i + 1) (by simpa using hi) he
          rw [show k + 1 + i = k + (i + 1) by omega]; exact this
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact hp
          · exact hn y hy

/-- The bits `β` below `k`, and from there on the levels that the free cells of one column have,
clock by clock. -/
def choose (β : Nat → Bool) (lvl : Nat → BitVec 20) (hs : List (Nat × Cell)) (k t : Nat) (i : Nat) : Bool :=
  if i < k then β i else (lvl (t + (i - k) / hs.length)).getLsbD (hs.getD ((i - k) % hs.length) (0, .free)).1

/-- From `k` on, the bits of `choose` are the levels of the free cells. -/
theorem choose_free (β : Nat → Bool) (lvl : Nat → BitVec 20) {hs : List (Nat × Cell)} (k t j : Nat) {i : Nat} (hi : i < hs.length) :
    choose β lvl hs k t (k + hs.length * j + i) = (lvl (t + j)).getLsbD hs[i].1 := by
  have h0 : 0 < hs.length := by omega
  rw [choose, ite_eq_right (by omega), show k + hs.length * j + i - k = hs.length * j + i by omega, Nat.mul_add_div h0,
    Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  simp [List.getD_eq_getElem?_getD, hi]

/-- The levels of one column are the input, for the bits `choose`. -/
theorem segment_ext {β β' : Nat → Bool} {lvl : Nat → BitVec 20} {hs : List (Nat × Cell)} {P K k m t : Nat} (D : List (Nat × Level))
    (hPk : P ≤ k) (hK : k + used m hs ≤ K) (hb : (hs.all fun x => x.2.below P) = true)
    (hβ : ∀ i, i < k + used m hs → β' i = choose β lvl hs k t i)
    (hin : ∀ j, t ≤ j → j < t + m → (∀ x ∈ hs, x.2.Allows β ((lvl j).getLsbD x.1)) ∧
      ∀ p, p < 20 → (∀ x ∈ hs, x.1 ≠ p) → (lvl j).getLsbD p = true) :
    Along (fun r j => lvl j = mix 20 (lanes β' K) r.ext) (segment (ones (K + 1)) k m hs D) t := by
  have hP : ∀ i, i < P → β' i = β i := fun i hi => by rw [hβ i (by omega), choose, ite_eq_left (by omega)]
  have one : ∀ j k', t ≤ j → j < t + m → (hasFree hs = true → k' + hs.length ≤ K) →
      (∀ i (h : i < hs.length), hs[i].2 = .free → β' (k' + i) = (lvl j).getLsbD hs[i].1) →
      lvl j = mix 20 (lanes β' K) (rowAt (ones (K + 1)) k' hs D).ext := by
    intro j k' h1 h2 h3 h4
    rw [rowAt, mix_spread β' (by decide) fun p _ => heard_below (by omega) hb h3]
    apply BitVec.eq_of_getLsbD_eq; intro p hp
    rw [getLsbD_wordOf _ _ hp]
    exact (heard_at hP hb (hin j h1 h2).1 h4 ((hin j h1 h2).2 p hp)).symm
  unfold segment
  by_cases hf : hasFree hs = true
  · have hu : used m hs = hs.length * m := by rw [used, ite_eq_left hf]
    rw [ite_eq_left hf, List.range_eq_range', along_range (P := fun r j => lvl j = mix 20 (lanes β' K) r.ext)
      (fun j => rowAt (ones (K + 1)) (k + hs.length * j) hs D)]
    intro j hj
    have hm : hs.length * j + hs.length ≤ hs.length * m := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    refine one (t + j) _ (by omega) (by omega) (fun _ => by rw [Nat.zero_add]; omega) fun i hi _ => ?_
    rw [Nat.zero_add, hβ _ (by omega), choose_free β lvl k t j hi]
  · rw [ite_eq_right hf]
    refine ⟨fun j h1 h2 => one j k h1 h2 (fun h => absurd h hf) fun i hi he => ?_, trivial⟩
    exact absurd (List.any_eq_true.mpr ⟨hs[i], List.getElem_mem hi, by simpa using he⟩) hf

/-- Columns only add bits. -/
theorem Drawing.le_bitsFrom (d : Drawing) : ∀ (sg : List (Nat × Nat)) (k : Nat), k ≤ d.bitsFrom k sg
  | [], _ => Nat.le_refl _
  | _ :: sg, _ => Nat.le_trans (Nat.le_add_right _ _) (d.le_bitsFrom sg _)

/-- **Free inputs become free bits.** For every input that fits the drawing there are bits, the
payload among them, for which the levels in the rows are the input. -/
theorem exists_bits (d : Drawing) (lvl : Nat → BitVec 20) {P K : Nat} : ∀ (sg : List (Nat × Nat)) (k t : Nat) (β : Nat → Bool), P ≤ k →
    d.bitsFrom k sg ≤ K → (∀ x ∈ sg, ((d.insAt x.2).all fun x => x.2.below P) = true) →
    AlongC (fun c j => (∀ x ∈ d.insAt c, x.2.Allows β ((lvl j).getLsbD x.1)) ∧
      ∀ p, p < 20 → (∀ x ∈ d.insAt c, x.1 ≠ p) → (lvl j).getLsbD p = true) sg t →
    ∃ β' : Nat → Bool, (∀ i, i < k → β' i = β i) ∧
      Along (fun r j => lvl j = mix 20 (lanes β' K) r.ext) (d.rowsFrom (ones (K + 1)) k sg) t
  | [], _, _, β, _, _, _, _ => ⟨β, fun _ _ => rfl, trivial⟩
  | x :: sg, k, t, β, hPk, hK, hb, hin => by
      have hc : ∀ i, i < P → choose β lvl (d.insAt x.2) k t i = β i := fun i hi => by rw [choose, ite_eq_left (by omega)]
      have hin2 : AlongC (fun c j => (∀ y ∈ d.insAt c, y.2.Allows (choose β lvl (d.insAt x.2) k t) ((lvl j).getLsbD y.1)) ∧
          ∀ p, p < 20 → (∀ y ∈ d.insAt c, y.1 ≠ p) → (lvl j).getLsbD p = true) sg (t + x.1) := by
        have key : ∀ (sg : List (Nat × Nat)) (t' : Nat), (∀ y ∈ sg, ((d.insAt y.2).all fun x => x.2.below P) = true) →
            AlongC (fun c j => (∀ y ∈ d.insAt c, y.2.Allows β ((lvl j).getLsbD y.1)) ∧
              ∀ p, p < 20 → (∀ y ∈ d.insAt c, y.1 ≠ p) → (lvl j).getLsbD p = true) sg t' →
            AlongC (fun c j => (∀ y ∈ d.insAt c, y.2.Allows (choose β lvl (d.insAt x.2) k t) ((lvl j).getLsbD y.1)) ∧
              ∀ p, p < 20 → (∀ y ∈ d.insAt c, y.1 ≠ p) → (lvl j).getLsbD p = true) sg t' := by
          intro sg
          induction sg with
          | nil => intro _ _ _; trivial
          | cons z sg ih =>
              intro t' hb h
              refine ⟨fun j h1 h2 => ⟨fun y hy => ?_, (h.1 j h1 h2).2⟩, ih _ (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h.2⟩
              have h3 := (h.1 j h1 h2).1 y hy
              have h4 := List.all_eq_true.mp (hb z List.mem_cons_self) y hy
              cases hy2 : y.2 with
              | bit i inv =>
                  rw [hy2] at h3 h4
                  simp only [Cell.below, decide_eq_true_eq] at h4
                  simp only [Cell.Allows, hc i h4]
                  exact h3
              | _ => rw [hy2] at h3; exact h3
        exact key sg _ (fun y hy => hb y (List.mem_cons_of_mem _ hy)) hin.2
      obtain ⟨β', h1, h2⟩ := exists_bits d lvl sg (k + used x.1 (d.insAt x.2)) (t + x.1) (choose β lvl (d.insAt x.2) k t) (by omega) hK
        (fun y hy => hb y (List.mem_cons_of_mem _ hy)) hin2
      refine ⟨β', fun i hi => ?_, ?_⟩
      · rw [h1 i (by omega), choose, ite_eq_left hi]
      · rw [Drawing.rowsFrom, Along.append, total_segment]
        exact ⟨segment_ext _ hPk (Nat.le_trans (d.le_bitsFrom sg _) hK) (hb x List.mem_cons_self) h1 hin.1, h2⟩

/-! ## Outputs -/

/-- Which output each of the 23 bits of `outBits` stands for. -/
theorem getLsbD_outBits (o : ChipOut) {i : Nat} (hi : i < 23) : (outBits o).getLsbD i =
    if i < 8 then o.uioOut.getLsbD i else if i < 15 then o.uoOut.getLsbD (i - 8) else o.uioOe.getLsbD (i - 15) := by
  simp only [outBits, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8, show i < 7 + 8 by omega]
  · by_cases h15 : i < 15
    · simp [h8, h15]
    · simp [h8, h15]

/-- A cell is shown when the bits it makes demands of are right. -/
theorem shown_of_demands {β : Nat → Bool} {s : Side} {p : Nat} {x : Cell} {o : ChipOut} (hf : x.fine s p = true)
    (h : ∀ y ∈ x.demands s p, (outBits o).getLsbD y.1 = y.2.at β) : x.Shown β s (pinDrive p o) := by
  have lo : ∀ v, p < 8 → (outBits o).getLsbD p = v → o.uioOut.getLsbD p = v := fun v hp h => by
    rw [getLsbD_outBits o (by omega), ite_eq_left hp] at h; exact h
  have mid : ∀ v, ¬ p < 8 → p < 15 → (outBits o).getLsbD p = v → o.uoOut.getLsbD (p - 8) = v := fun v hp hp' h => by
    rw [getLsbD_outBits o (by omega), ite_eq_right hp, ite_eq_left hp'] at h; exact h
  have oe : ∀ v, p < 8 → (outBits o).getLsbD (15 + p) = v → o.uioOe.getLsbD p = v := fun v hp h => by
    rw [getLsbD_outBits o (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 15 + p - 15 = p by omega] at h; exact h
  by_cases hp : p < 8
  · cases x with
    | free => trivial
    | float =>
        have h1 := oe _ hp (h (15 + p, .const false) (by simp [Cell.demands]))
        simp only [Cell.Shown, pinDrive, hp, ite_true, h1, Level.at]; rfl
    | low =>
        have h0 := lo _ hp (h (p, .const false) (by simp [Cell.demands]))
        have h1 := oe _ hp (h (15 + p, .const true) (by simp [Cell.demands, hp]))
        simp only [Cell.Shown, pinDrive, hp, ite_true, h0, h1, Level.at]
    | high =>
        by_cases hs : s = .pulls
        · have h1 := oe _ hp (h (15 + p, .const false) (by simp [Cell.demands, hs]))
          simp only [Cell.Shown, pinDrive, hp, ite_true, h1, Level.at, hs]; rfl
        · have h0 := lo _ hp (h (p, .const true) (by simp [Cell.demands, hs]))
          have h1 := oe _ hp (h (15 + p, .const true) (by simp [Cell.demands, hs, hp]))
          simp only [Cell.Shown, pinDrive, hp, ite_true, h0, h1, Level.at, hs, ite_false]
    | bit i inv =>
        by_cases hs : s = .pulls
        · have h0 := lo _ hp (h (p, .const false) (by simp [Cell.demands, hs]))
          have h1 := oe _ hp (h (15 + p, .bit i (!inv)) (by simp [Cell.demands, hs]))
          simp only [Cell.Shown, pinDrive, hp, ite_true, h0, h1, Level.at, hs, true_and]
          cases β i <;> cases inv <;> simp
        · have h0 := lo _ hp (h (p, .bit i inv) (by simp [Cell.demands, hs]))
          have h1 := oe _ hp (h (15 + p, .const true) (by simp [Cell.demands, hs, hp]))
          simp only [Cell.Shown, pinDrive, hp, ite_true, h0, h1, Level.at, hs, false_and, ite_false]
  · simp only [Cell.fine, hp, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨hp', rfl⟩, hx⟩ := hf
    cases x with
    | free => trivial
    | float => exact absurd rfl hx
    | low =>
        have h0 := mid _ hp hp' (h (p, .const false) (by simp [Cell.demands]))
        simp only [Cell.Shown, pinDrive, hp, ite_false, h0, Level.at]
    | high =>
        have h0 := mid _ hp hp' (h (p, .const true) (by simp [Cell.demands]))
        simp [Cell.Shown, pinDrive, hp, h0, Level.at]
    | bit i inv =>
        have h0 := mid _ hp hp' (h (p, .bit i inv) (by simp [Cell.demands]))
        simp [Cell.Shown, pinDrive, hp, h0, Level.at]

/-- A bit is in the mask if something is demanded of it. -/
theorem getLsbD_maskOf (D : List (Nat × Level)) {i : Nat} (hi : i < 23) : (maskOf D).getLsbD i = D.any fun x => decide (x.1 = i) := by
  have key : ∀ (D : List (Nat × Level)) (z : BitVec 23),
      (D.foldl (fun m x => m ||| 1#23 <<< x.1) z).getLsbD i = (z.getLsbD i || D.any fun x => decide (x.1 = i)) := by
    intro D
    induction D with
    | nil => intro z; simp
    | cons x D ih =>
        intro z
        have hx : (1#23 <<< x.1).getLsbD i = decide (x.1 = i) := by
          rw [BitVec.getLsbD_shiftLeft]
          by_cases h : x.1 = i
          · subst h; simp [hi]
          · by_cases h2 : i < x.1
            · simp [h, h2]
            · simp [h, h2, hi, show i - x.1 ≠ 0 by omega]
        rw [List.foldl_cons, ih, BitVec.getLsbD_or, hx, List.any_cons, Bool.or_assoc]
  rw [maskOf, key]; simp

/-- What a consistent list demands is so when the outputs are right under the mask. -/
theorem demands_of_row {β : Nat → Bool} {D : List (Nat × Level)} (hc : consistent D = true) {v : BitVec 23}
    (h : (v ^^^ wordOf β 23 (look D)) &&& maskOf D = 0) : ∀ x ∈ D, v.getLsbD x.1 = x.2.at β := by
  intro x hx
  have h1 := List.all_eq_true.mp hc x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := congrArg (·.getLsbD x.1) h
  have hm : (D.any fun y => decide (y.1 = x.1)) = true := List.any_eq_true.mpr ⟨x, hx, by simp⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_wordOf _ _ h1.1, getLsbD_maskOf D h1.1, hm, h1.2, Bool.and_true] at h2
  revert h2
  cases v.getLsbD x.1 <;> cases x.2.at β <;> simp

/-- If the demands need only the bits below `P`, so does the one on bit `i`. -/
theorem look_below {P : Nat} {D : List (Nat × Level)} (h : ∀ x ∈ D, x.2.below P = true) (i : Nat) : (look D i).below P = true := by
  unfold look
  split
  · rename_i x hx; exact h x (List.mem_of_find?_eq_some hx)
  · rfl

/-- The demands of a cell need no other payload bits than the cell does. -/
theorem demands_below {P : Nat} {s : Side} {p : Nat} {x : Cell} (h : x.below P = true) : ∀ y ∈ x.demands s p, y.2.below P = true := by
  intro y hy
  cases x with
  | bit i inv =>
      simp only [Cell.demands] at hy
      split at hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · rfl
        · exact h
      · split at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        · rcases hy with rfl | rfl
          · exact h
          · rfl
        · obtain rfl := hy; exact h
  | _ =>
      simp only [Cell.demands] at hy
      repeat' split at hy
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        try (rcases hy with rfl | rfl <;> rfl)
        try (obtain rfl := hy; rfl)

/-- If `Along` holds for the rows of a segment, every clock of the segment has a row for which `Q`
holds. -/
theorem segment_out {Q : Row → Nat → Prop} {u k m t : Nat} {hs : List (Nat × Cell)} {D : List (Nat × Level)}
    (h : Along Q (segment u k m hs D) t) : ∀ j, t ≤ j → j < t + m → ∃ k', Q (rowAt u k' hs D) j := by
  intro j h1 h2
  unfold segment at h
  split at h
  · rw [List.range_eq_range', along_range (P := Q) (fun j => rowAt u (k + hs.length * j) hs D)] at h
    have := h (j - t) (by omega)
    rw [show t + (j - t) = j by omega] at this
    exact ⟨_, this⟩
  · exact ⟨k, h.1 j h1 h2⟩

/-- What the row of a column demands is drawn. -/
theorem Drawing.column_shown (d : Drawing) {β : Nat → Bool} {P K c : Nat} (hPK : P ≤ K) (ho : d.okAt P c = true) {o : ChipOut}
    (h : (outBits o ^^^ mix 23 (lanes β K) (spread (ones (K + 1)) 23 (look (d.demandsAt c)))) &&& maskOf (d.demandsAt c) = 0) :
    ∀ x ∈ d.outsAt c, x.2.2.Shown β x.1 (pinDrive x.2.1 o) := by
  intro y hy
  simp only [Drawing.okAt, Bool.and_eq_true] at ho
  obtain ⟨⟨⟨_, ho1⟩, ho2⟩, _⟩ := ho
  have hy1 := List.all_eq_true.mp ho1 y hy
  rw [Bool.and_eq_true] at hy1
  have hb : ∀ z ∈ d.demandsAt c, z.2.below P = true := by
    intro z hz
    obtain ⟨w, hw, hz⟩ := List.mem_flatMap.mp hz
    have := List.all_eq_true.mp ho1 w hw
    rw [Bool.and_eq_true] at this
    exact demands_below this.2 z hz
  have hbK : ∀ i, (look (d.demandsAt c) i).below K = true := fun i => by
    have := look_below hb i
    cases hl : look (d.demandsAt c) i with
    | const b => rfl
    | bit i inv => rw [hl] at this; simp [Level.below] at this ⊢; omega
  rw [mix_spread β (by decide) fun i _ => hbK i] at h
  exact shown_of_demands hy1.1 fun z hz => demands_of_row ho2 h z (List.mem_flatMap.mpr ⟨y, hy, hz⟩)

/-- What the rows demand is drawn. -/
theorem rows_shown (d : Drawing) {β : Nat → Bool} {P K : Nat} (hPK : P ≤ K) (out : Nat → ChipOut) : ∀ (sg : List (Nat × Nat)) (k t : Nat),
    (∀ x ∈ sg, d.okAt P x.2 = true) →
    Along (fun r j => (outBits (out j) ^^^ mix 23 (lanes β K) r.want) &&& r.mask = 0) (d.rowsFrom (ones (K + 1)) k sg) t →
    AlongC (fun c j => ∀ x ∈ d.outsAt c, x.2.2.Shown β x.1 (pinDrive x.2.1 (out j))) sg t
  | [], _, _, _, _ => trivial
  | x :: sg, k, t, hok, h => by
      rw [Drawing.rowsFrom, Along.append, total_segment] at h
      refine ⟨fun j h1 h2 => ?_, rows_shown d hPK out sg _ _ (fun y hy => hok y (List.mem_cons_of_mem _ hy)) h.2⟩
      obtain ⟨k', hq⟩ := segment_out h.1 j h1 h2
      exact d.column_shown hPK (hok x List.mem_cons_self) hq

/-! ## Clocks and columns -/

/-- For the columns from `s` on, `AlongC` says that `Q` holds for every column in all of its
clocks. -/
theorem alongC_from {Q : Nat → Nat → Prop} (d : Drawing) (gap : Nat → Nat) : ∀ n s : Nat,
    AlongC Q ((List.range' s n).map fun c => (d.len gap c, c)) (d.start gap s) ↔
      ∀ c, s ≤ c → c < s + n → ∀ t, d.start gap c ≤ t → t < d.start gap (c + 1) → Q c t
  | 0, s => by simp only [List.range'_zero, List.map_nil, AlongC, true_iff]; intro c h1 h2; omega
  | n + 1, s => by
      rw [List.range'_succ, List.map_cons]
      simp only [AlongC]
      rw [show d.start gap s + d.len gap s = d.start gap (s + 1) from rfl, alongC_from d gap n (s + 1)]
      constructor
      · rintro ⟨h1, h2⟩ c hc hc' t h3 h4
        by_cases h : c = s
        · subst h; exact h1 t h3 h4
        · exact h2 c (by omega) (by omega) t h3 h4
      · intro h
        exact ⟨fun t h1 h2 => h s (Nat.le_refl _) (by omega) t h1 h2, fun c h1 h2 => h c (by omega) (by omega)⟩

/-- Every clock of a drawing is in its column. -/
theorem alongC_segments {Q : Nat → Nat → Prop} (d : Drawing) (gap : Nat → Nat) :
    AlongC Q (d.segments gap) 0 ↔ ∀ c t, d.At gap c t → Q c t := by
  have h := alongC_from (Q := Q) d gap d.width 0
  rw [← List.range_eq_range'] at h
  exact h.trans ⟨fun h c t ht => h c (Nat.zero_le _) (by have := ht.1; omega) t ht.2.1 ht.2.2,
    fun h c _ h2 t h3 h4 => h c t ⟨by omega, h3, h4⟩⟩

/-- The columns `sg` up to clock `T`. The last one may be cut short. -/
def upTo : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | T, x :: sg => if T ≤ x.1 then [(T, x.2)] else x :: upTo (T - x.1) sg

/-- Each column of `upTo T sg` is one of the columns `sg`. -/
theorem mem_upTo {x : Nat × Nat} : ∀ {sg : List (Nat × Nat)} {T : Nat}, x ∈ upTo T sg → ∃ y ∈ sg, x.2 = y.2
  | [], _, h => absurd h (by simp [upTo])
  | y :: sg, T, h => by
      unfold upTo at h
      split at h
      · rw [List.mem_singleton] at h
        exact ⟨y, List.mem_cons_self, by rw [h]⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨z, hz, e⟩ := mem_upTo h
          exact ⟨z, List.mem_cons_of_mem _ hz, e⟩

/-- Along `upTo T sg` means along `sg`, up to clock `T`. -/
theorem alongC_upTo {Q : Nat → Nat → Prop} : ∀ (sg : List (Nat × Nat)) (T t : Nat), AlongC Q (upTo T sg) t ↔ AlongC (fun c j => j < t + T → Q c j) sg t
  | [], _, _ => Iff.rfl
  | x :: sg, T, t => by
      have past : ∀ (sg : List (Nat × Nat)) (s : Nat), t + T ≤ s → AlongC (fun c j => j < t + T → Q c j) sg s := by
        intro sg
        induction sg with
        | nil => intro _ _; trivial
        | cons y sg ih => intro s hs; exact ⟨fun j h1 _ h3 => absurd h3 (by omega), ih _ (by omega)⟩
      unfold upTo
      split
      · exact ⟨fun h => ⟨fun j h1 _ h3 => h.1 j h1 h3, past sg _ (by omega)⟩, fun h => ⟨fun j h1 h2 => h.1 j h1 (by omega) h2, trivial⟩⟩
      · have ih := alongC_upTo (Q := Q) sg (T - x.1) (t + x.1)
        rw [show t + x.1 + (T - x.1) = t + T by omega] at ih
        exact ⟨fun h => ⟨fun j h1 h2 _ => h.1 j h1 h2, ih.mp h.2⟩, fun h => ⟨fun j h1 h2 => h.1 j h1 h2 (by omega), ih.mpr h.2⟩⟩

/-- A column with a break mark lasts `gap` clocks longer. -/
theorem Drawing.len_eq (d : Drawing) (gap : Nat → Nat) (c : Nat) : d.len gap c = d.len (fun _ => 0) c + if c ∈ d.breaks then gap c else 0 := by
  simp [Drawing.len]

/-- The breaks have no part in the free bits. -/
theorem Drawing.used_len (d : Drawing) {P c : Nat} (h : d.okAt P c = true) (gap : Nat → Nat) :
    used (d.len gap c) (d.insAt c) = used (d.len (fun _ => 0) c) (d.insAt c) := by
  simp only [Drawing.okAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h.2 with h | h
  · rw [d.len_eq gap, ite_eq_right h, Nat.add_zero]
  · simp [used, h]

/-- The rows of a drawing are its marked rows, stretched. -/
theorem Drawing.stretch_rows (d : Drawing) {P : Nat} (gap : Nat → Nat) (u : Nat) : ∀ (cs : List Nat) (k : Nat), (∀ c ∈ cs, d.okAt P c = true) →
    Stretch (d.markedFrom u k cs) (d.rowsFrom u k (cs.map fun c => (d.len gap c, c)))
  | [], _, _ => .nil
  | c :: cs, k, h => by
      have hc := h c List.mem_cons_self
      rw [List.map_cons, Drawing.markedFrom, Drawing.rowsFrom, d.used_len hc gap]
      have ih := d.stretch_rows gap u cs (k + used (d.len (fun _ => 0) c) (d.insAt c)) fun c h' => h c (List.mem_cons_of_mem _ h')
      by_cases hb : c ∈ d.breaks
      · simp only [Drawing.okAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
        have hf : hasFree (d.insAt c) = false := hc.2.resolve_left fun h => h hb
        simp only [segment, hf, hb, decide_true]
        rw [d.len_eq gap, ite_eq_left hb]
        exact .more _ ih
      · rw [d.len_eq gap, ite_eq_right hb, Nat.add_zero]
        exact ih.map _

/-- The number of free bits doesn't depend on how long the breaks are. -/
theorem Drawing.bitsFrom_eq (d : Drawing) {P : Nat} (gap : Nat → Nat) : ∀ (cs : List Nat) (k : Nat), (∀ c ∈ cs, d.okAt P c = true) →
    d.bitsFrom k (cs.map fun c => (d.len gap c, c)) = d.bitsFrom k (cs.map fun c => (d.len (fun _ => 0) c, c))
  | [], _, _ => rfl
  | c :: cs, k, h => by
      rw [List.map_cons, List.map_cons, Drawing.bitsFrom, Drawing.bitsFrom, d.used_len (h c List.mem_cons_self) gap]
      exact d.bitsFrom_eq gap cs _ fun c h' => h c (List.mem_cons_of_mem _ h')

/-! ## The check -/

/-- The chip `F` in every lane, with a word that depends on the bits pushed into the TX FIFO of
machine `x.1` for every `x` in `tx`. -/
def begin (u : Nat) (F : ChipState) (tx : List (Fin 3 × (Nat → Level))) : Chip :=
  tx.foldl (fun c x => c.act (some (.push x.1 (spread u 32 x.2)))) (Chip.of u F)

/-- Every bit of the word is below `P`. -/
def allBelow (P : Nat) (f : Nat → Level) : Bool := (List.range 32).all fun i => (f i).below P

/-- **The check of a drawing.** `P` is the number of payload bits, `F` the chip with its programs
loaded and its machines on, `tx` the words that are in the TX FIFOs at the start and `rx` those that
have to be in the RX FIFOs at the end, as functions of the payload. -/
def Drawing.check (d : Drawing) (P : Nat) (F : ChipState) (tx : List (Fin 3 × (Nat → Level))) (rx : List (Fin 3 × List (Nat → Level))) :
    Bool :=
  ((List.range d.width).all fun c => d.okAt P c) && (tx.all fun x => allBelow P x.2) && (rx.all fun x => x.2.all (allBelow P)) &&
  force (d.bitsFrom P (d.segments fun _ => 0)) fun K => force (everyLane (K + 1)) fun u => forceSpine (program F) fun prog =>
  match runMarked u F prog (join (d.markedFast u P (List.range d.width))) [begin u F tx] with
  | none => false
  | some cs => cs.all fun c => rx.all fun x => decide ((c.mach x.1).rx = x.2.map (spread u 32))

/-- Input lines are on pins that exist, and two of them on one pin say the same. -/
def Drawing.possible (d : Drawing) : Bool :=
  d.lines.all fun l => !decide (l.side = .hears) ||
    (decide (l.pin < 20) && d.lines.all fun l' => !decide (l'.side = .hears ∧ l'.pin = l.pin) || decide (l'.cells = l.cells))

-- only the kernel evaluates a check, and the elaborator must not try to
attribute [irreducible] Drawing.check

section Correct

variable {n : Nat} {S : List Nat} (hS : Odd n S)
include hS

/-- A chip that is the same in every lane mixes to that chip. -/
theorem mix_of {F : ChipState} (hF : F.sms.size = numSM) : (Chip.of (ones n) F).mix F S = F := by
  have hs : #[F.sm 0, F.sm 1, F.sm 2] = F.sms := by
    apply Array.ext
    · simp [hF, numSM]
    · intro i h1 h2
      have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at h1; omega
      rcases this with rfl | rfl | rfl <;> simp [ChipState.sm, Array.getD, hF, numSM]
  have hl : ∀ l : List Word, (l.map (rep (ones n))).map (mix 32 S) = l := fun l => by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id l]
    exact List.map_congr_left fun v _ => mix_rep hS (by decide) v
  have hm : ∀ s : SMState, (Mach.of (ones n) s).mix S = s := fun s => by
    simp only [Mach.of, Mach.mix, mix_rep hS (by decide : 32 ≤ 64), hl]
  have hp : (Pins.of (ones n) F.shared).mix S = F.shared := by
    simp only [Pins.of, Pins.mix, mix_rep hS (by decide : 32 ≤ 64)]
  simp only [Chip.of, Chip.mix, hm, hp, mix_rep hS (by decide : 20 ≤ 64), hs]

omit hS in
/-- The machines of a mix are the mixes of the machines. -/
theorem mach_mix (F : ChipState) (c : Chip) (i : Fin 3) : (c.mix F S).sm i = (c.mach i).mix S := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  match i with
  | 0 | 1 | 2 => rfl

omit hS in
/-- A word that is pushed in every lane is pushed into the mix. -/
theorem push_mix (F : ChipState) (c : Chip) (sm : Fin 3) (X : Nat) :
    (c.act (some (.push sm X))).mix F S = push (c.mix F S) sm (mix 32 S X) := by
  have hf : ∀ m : Mach, (m.mix S).tx.isFull = decide (m.tx.length ≥ fifoDepth) := by intro m; simp [Fifo.isFull, Mach.mix]
  rw [push_eq, mach_mix, hf]
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  simp only [Chip.act, decide_eq_true_eq]
  split
  · match sm with
    | 0 | 1 | 2 => rfl
  · match sm with
    | 0 | 1 | 2 => simp [Chip.mach, Chip.put, Chip.mix, ChipState.setSM, Mach.mix, Fifo.push]

end Correct

/-- The lanes at the start, mixed: the chip `F` with the words for the bits `β` in its FIFOs. -/
theorem begin_mix {β : Nat → Bool} {K : Nat} {F : ChipState} (hF : F.sms.size = numSM) (tx : List (Fin 3 × (Nat → Level)))
    (h : ∀ x ∈ tx, ∀ i, i < 32 → (x.2 i).below K = true) :
    (begin (ones (K + 1)) F tx).mix F (lanes β K) = tx.foldl (fun st x => push st x.1 (wordOf β 32 x.2)) F := by
  have key : ∀ (tx : List (Fin 3 × (Nat → Level))) (c : Chip) (st : ChipState), (∀ x ∈ tx, ∀ i, i < 32 → (x.2 i).below K = true) →
      c.mix F (lanes β K) = st → (tx.foldl (fun c x => c.act (some (.push x.1 (spread (ones (K + 1)) 32 x.2)))) c).mix F (lanes β K) =
        tx.foldl (fun st x => push st x.1 (wordOf β 32 x.2)) st := by
    intro tx
    induction tx with
    | nil => intro c st _ h; exact h
    | cons x tx ih =>
        intro c st h hc
        refine ih _ _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) ?_
        rw [push_mix, hc, mix_spread β (by decide) (h x List.mem_cons_self)]
  exact key tx _ _ h (mix_of (lanes_odd β K) hF)

/-- A word depends only on the bits that it needs. -/
theorem wordOf_congr {β β' : Nat → Bool} {P w : Nat} (h : ∀ i, i < P → β' i = β i) {f : Nat → Level} (hf : ∀ i, i < w → (f i).below P = true) :
    wordOf β' w f = wordOf β w f := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_wordOf _ _ hi, getLsbD_wordOf _ _ hi]
  have := hf i hi
  cases hx : f i with
  | const b => rfl
  | bit j inv => rw [hx] at this; simp only [Level.below, decide_eq_true_eq] at this; simp only [Level.at, h j this]

end Wave
