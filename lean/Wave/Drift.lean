import Wave.Drawing

/-!
# How much can the receiver clock drift?

On two boards each chip has its own clock. All that is assumed about the two clocks here is how far
they may drift apart (`Drift`): while the listener does `j` clocks, the sender does more than
`a / c * j - 1` and fewer than `b / c * j + 1`. That's so for two steady clocks whose ratio is
between `a / c` and `b / c`, wherever their edges are (`Drift.steady`), and the ratio may also
change on the way.

The listener finds the frame by its first edge, and from then on it counts its own clocks. So the
later it looks, the less it knows about where the sender is. `Drawing.heardApart` is what it can
still rely on. In each of its clocks a line has the level that the drawing has in all columns in
which the sender may be, or any level if those don't agree. `Wave.Clocks` has the theorem about two
chips.
-/

namespace Wave

/-- `τ t` is the number of clocks that the other chip has done when this one does its clock `t`. In
every stretch in which this one does `j` clocks, the other one does more than `a / c * j - 1` and
fewer than `b / c * j + 1`. -/
def Drift (a b c : Nat) (τ : Nat → Nat) : Prop :=
  ∀ t j, τ t ≤ τ (t + j) ∧ a * j < c * (τ (t + j) - τ t + 1) ∧ c * (τ (t + j) - τ t) < b * j + c

/-- Two steady clocks: the other chip does `q` clocks while this one does `p`, and it is `r / p` of
a clock ahead at the start. -/
theorem Drift.steady {a b c p q : Nat} (r : Nat) (hp : 0 < p) (hc : 0 < c) (ha : a * p ≤ c * q) (hb : c * q ≤ b * p) : Drift a b c fun t => (t * q + r) / p := by
  intro t j
  show (t * q + r) / p ≤ ((t + j) * q + r) / p ∧ a * j < c * (((t + j) * q + r) / p - (t * q + r) / p + 1) ∧ c * (((t + j) * q + r) / p - (t * q + r) / p) < b * j + c
  have e : (t + j) * q + r = (t * q + r) + j * q := by rw [Nat.add_mul]; omega
  have hle : (t * q + r) / p ≤ ((t + j) * q + r) / p := Nat.div_le_div_right (by omega)
  -- the two divisions with their remainders
  have h1 := Nat.div_add_mod (t * q + r) p
  have h2 := Nat.div_add_mod ((t + j) * q + r) p
  have m1 := Nat.mod_lt (t * q + r) hp
  have m2 := Nat.mod_lt ((t + j) * q + r) hp
  generalize (t * q + r) / p = x at *
  generalize ((t + j) * q + r) / p = y at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h3 : p * d < j * q + p := by rw [Nat.mul_add] at h2; omega
  have h4 : j * q < p * d + p := by rw [Nat.mul_add] at h2; omega
  refine ⟨hle, ?_, ?_⟩ <;> rw [Nat.add_sub_cancel_left]
  · refine Nat.lt_of_mul_lt_mul_right (a := p) ?_
    calc a * j * p = a * p * j := by rw [Nat.mul_assoc, Nat.mul_comm j, ← Nat.mul_assoc]
      _ ≤ c * q * j := Nat.mul_le_mul_right j ha
      _ = c * (j * q) := by rw [Nat.mul_assoc, Nat.mul_comm q]
      _ < c * (p * d + p) := Nat.mul_lt_mul_of_pos_left h4 hc
      _ = c * (d + 1) * p := by rw [show p * d + p = (d + 1) * p by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p d], Nat.mul_assoc]
  · refine Nat.lt_of_mul_lt_mul_right (a := p) ?_
    calc c * d * p = c * (p * d) := by rw [Nat.mul_assoc, Nat.mul_comm d]
      _ < c * (j * q + p) := Nat.mul_lt_mul_of_pos_left h3 hc
      _ = c * q * j + c * p := by rw [Nat.mul_add, Nat.mul_comm j q, Nat.mul_assoc]
      _ ≤ b * p * j + c * p := Nat.add_le_add_right (Nat.mul_le_mul_right j hb) _
      _ = (b * j + c) * p := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm p, ← Nat.mul_assoc]

/-- The column of the first edge: before it every line stays as it is in the first column. -/
def Drawing.edge (d : Drawing) : Nat := ((List.range d.width).find? fun i => d.lines.any fun l => !decide (l.cell i = l.cell 0)).getD d.width

/-- What a line shows for certain in clock `j` of a frame, counted by the listener from the clock in
which it sees the first edge. By then the sender has done at least `a * j / c` and at most
`(b * (j + 1) - 1) / c` clocks of its own since that edge: the cell of these columns if they all
have the same one, and anything if not. -/
def Drawing.sureCell (d : Drawing) (a b c : Nat) (l : Line) (j : Nat) : Cell :=
  let first := a * j / c / d.unit + d.edge
  let last := (b * (j + 1) - 1) / c / d.unit + d.edge
  if (List.range (last - first)).all fun i => decide (l.cell (first + 1 + i) = l.cell first) then l.cell first else .free

/-- The clocks of the listener, from the one in which it sees the first edge, in which the sender is
still busy with the drawing for certain. -/
def Drawing.heardClocks (d : Drawing) (b c : Nat) : Nat := c * (d.unit * (d.width - d.edge)) / b

/-- What a listener with a clock of its own can rely on: the wires at rest until the first edge, and
then a column for each of its clocks (`Drawing.sureCell`). It is switched on `k` clocks before the
first cell, or earlier. -/
def Drawing.heardApart (d : Drawing) (k a b c : Nat) : Drawing :=
  { unit := 1, lead := k, width := d.heardClocks b c + 1, breaks := [0]
    lines := d.lines.map fun l => { pin := l.pin, side := .hears, cells := l.cell 0 :: (List.range (d.heardClocks b c)).map (d.sureCell a b c l) } }

/-- If the sender has done `s` clocks since the first edge, more than `a / c * j - 1` and fewer than
`b / c * (j + 1)`, then every level that its cell allows is one that the listener expects in its
clock `j`. -/
theorem Drawing.sureCell_allows {d : Drawing} {a b c : Nat} {l : Line} {j s : Nat} (hc : 0 < c) (lo : a * j < c * (s + 1)) (hi : c * s < b * (j + 1)) {β : Nat → Bool} {v : Bool}
    (h : (l.cell (s / d.unit + d.edge)).Allows β v) : (d.sureCell a b c l j).Allows β v := by
  have h1 : a * j / c / d.unit ≤ s / d.unit := Nat.div_le_div_right (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul lo))
  have h2 : s / d.unit ≤ (b * (j + 1) - 1) / c / d.unit := Nat.div_le_div_right ((Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega))
  rw [Drawing.sureCell]
  split
  · rename_i hall
    by_cases he : s / d.unit = a * j / c / d.unit
    · rwa [he] at h
    · have := List.all_eq_true.mp hall (s / d.unit - a * j / c / d.unit - 1) (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq, show a * j / c / d.unit + d.edge + 1 + (s / d.unit - a * j / c / d.unit - 1) = s / d.unit + d.edge by omega] at this
      rwa [this] at h
  · exact True.intro

/-- The first edge is not in the first column. -/
theorem Drawing.edge_pos {d : Drawing} (h : 0 < d.width) : 0 < d.edge := by
  refine Nat.pos_of_ne_zero fun e => ?_
  unfold Drawing.edge at e
  cases hf : (List.range d.width).find? fun i => d.lines.any fun l => !decide (l.cell i = l.cell 0) with
  | none => rw [hf, Option.getD_none] at e; omega
  | some i =>
      rw [hf, Option.getD_some] at e
      subst e
      have := List.find?_some hf
      simp at this

/-- Before the column of the first edge every line has the cell of the first column. -/
theorem Drawing.cell_before_edge {d : Drawing} {i : Nat} (hi : i < d.edge) {l : Line} (hl : l ∈ d.lines) : i < d.width ∧ l.cell i = l.cell 0 := by
  unfold Drawing.edge at hi
  have key : ∀ i, (i < d.width → ¬ (d.lines.any fun l => !decide (l.cell i = l.cell 0)) = true) → i < d.width → i < d.width ∧ l.cell i = l.cell 0 := by
    intro i h hw
    have := h hw
    rw [List.any_eq_true] at this
    exact ⟨hw, Decidable.byContradiction fun hne => this ⟨l, hl, by simp [hne]⟩⟩
  cases hf : (List.range d.width).find? fun i => d.lines.any fun l => !decide (l.cell i = l.cell 0) with
  | none =>
      rw [hf, Option.getD_none] at hi
      exact key i (fun hw => List.find?_eq_none.mp hf i (List.mem_range.mpr hw)) hi
  | some e =>
      rw [hf, Option.getD_some] at hi
      obtain ⟨-, he, hall⟩ := List.find?_range_eq_some.mp hf
      have hw := List.mem_range.mp he
      exact key i (fun _ => by simpa using hall i hi) (by omega)

/-- Before the first edge the clock is in a column in which every line is as in the first one. -/
theorem Drawing.at_before (d : Drawing) (gap : Nat → Nat) {t : Nat} : ∀ e, t < d.start gap e → ∃ i, i < e ∧ d.start gap i ≤ t ∧ t < d.start gap (i + 1)
  | 0 => fun h => absurd h (Nat.not_lt_zero _)
  | e + 1 => fun h => by
      by_cases he : t < d.start gap e
      · obtain ⟨i, h1, h2⟩ := Drawing.at_before d gap e he
        exact ⟨i, by omega, h2⟩
      · exact ⟨e, by omega, by omega, h⟩

/-- In a drawing without breaks each column after the first one has `unit` clocks. -/
theorem Drawing.start_from {d : Drawing} (h : d.breaks = []) (gap : Nat → Nat) {e : Nat} (he : 0 < e) : ∀ c, d.start gap (c + e) = d.start gap e + d.unit * c
  | 0 => by simp
  | c + 1 => by
      rw [show c + 1 + e = c + e + 1 by omega, Drawing.start, Drawing.start_from h gap he c]
      simp [Drawing.len, h, Nat.mul_add, show ¬ (c = 0 ∧ e = 0) by omega]
      omega

/-- In a drawing without breaks the clock `s` after the first edge is in column
`s / d.unit + d.edge`. -/
theorem Drawing.at_after {d : Drawing} (h : d.breaks = []) (hw : 0 < d.width) (gap : Nat → Nat) {s : Nat} (hs : s < d.unit * (d.width - d.edge)) :
    d.At gap (s / d.unit + d.edge) (d.start gap d.edge + s) := by
  have hu : 0 < d.unit := Nat.pos_of_ne_zero fun e => by rw [e] at hs; omega
  have h1 := Nat.div_add_mod s d.unit
  have h2 := Nat.mod_lt s hu
  have h3 := Nat.div_lt_of_lt_mul hs
  have e1 := Drawing.start_from h gap (Drawing.edge_pos hw) (s / d.unit)
  have e2 := Drawing.start_from h gap (Drawing.edge_pos hw) (s / d.unit + 1)
  rw [Nat.mul_add, Nat.mul_one, show s / d.unit + 1 + d.edge = s / d.unit + d.edge + 1 by omega] at e2
  exact ⟨Nat.add_lt_of_lt_sub h3, by omega, by omega⟩

/-- When the columns of `Drawing.heardApart` begin: the first one lasts `k + 1` clocks and the gap,
and each of the others one clock. -/
theorem Drawing.start_heardApart (d : Drawing) (k a b c : Nat) (gap : Nat → Nat) : ∀ i, (d.heardApart k a b c).start gap (i + 1) = k + 1 + gap 0 + i
  | 0 => by simp [Drawing.start, Drawing.len, Drawing.heardApart]
  | i + 1 => by rw [Drawing.start, Drawing.start_heardApart d k a b c gap i]; simp [Drawing.len, Drawing.heardApart]; omega

/-- The first number with a property, if there is one. -/
theorem first_of {P : Nat → Prop} [DecidablePred P] : ∀ n, P n → ∃ x, P x ∧ ∀ y, y < x → ¬ P y := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro h
      by_cases he : ∃ y, y < n ∧ P y
      · obtain ⟨y, hy, hp⟩ := he; exact ih y hy hp
      · exact ⟨n, h, fun y hy hp => he ⟨y, hy, hp⟩⟩

end Wave
