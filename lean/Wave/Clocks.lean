import Wave.Meets
import Wave.Drift

/-!
# A separate clock for each chip

`Drawing.arrives` joins two chips that run on one clock. Here each of them has a clock of its own,
and all we know about the two is how far they may drift apart (`Drift`). `Drawing.heardApart` is
what a listener can still rely on then. If its program passes the check of that, every payload
arrives (`Drawing.arrives_apart`). The listener has to be switched on `k` of its clocks before the
sender or earlier, and when the sender is switched on it must not have come to its first edge yet.

This is about time and not about voltages. If a wire changes just as the listener's clock ticks, its
input flip-flop takes the old level or the new one here, and never something in between.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs Corollary.Programs Rtl Rtl.Chip

/-- The wires of a chip that shows the drawing fit what the listener can rely on, when the sender
starts `g` clocks later, the wires are idle until then, and the two clocks drift apart by `a / c` to
`b / c`. The first edge comes in the listener's clock `g + x`, the first one in which the sender has
done it. -/
theorem Drawing.Shows.fits_apart {d : Drawing} (hd : d.sends = true) {gap : Nat → Nat} {β : Nat → Bool} {out : Nat → ChipOut} (h : d.Shows gap β out) {k a b c g x : Nat} (hk : k ≤ g) (hb : 0 < b)
    (hc : 0 < c) {τ : Nat → Nat} (hτ : Drift a b c τ) (h0 : τ 0 < d.start gap d.edge) (hx : d.start gap d.edge ≤ τ x) (hx' : ∀ y, y < x → τ y < d.start gap d.edge) :
    (d.heardApart k a b c).Fits (fun _ => g + x - (k + 1)) β fun t => if t < g then d.idle else d.wires (out (τ (t - g))) := by
  obtain ⟨⟨hw, hbr⟩, hl⟩ := Drawing.sends_iff.mp hd
  have x0 : 0 < x := Nat.pos_of_ne_zero fun e => by subst e; omega
  intro i t hat
  obtain ⟨h1, h2, h3⟩ := hat
  have h1 : i < d.heardClocks b c + 1 := h1
  refine ⟨fun l' hl' _ => ?_, fun p hp hn => ?_⟩
  · obtain ⟨l, hm, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨⟨hs, hp⟩, hi⟩ := hl l hm
    show (Line.cell _ i).Allows β ((if t < g then d.idle else d.wires (out (τ (t - g)))).getLsbD l.pin)
    cases i with
    | zero =>
        rw [Drawing.start_heardApart] at h3
        show (l.cell 0).Allows β _
        by_cases ht : t < g
        · rw [ite_eq_left ht]
          exact Cell.steady_allows hi β
        · rw [ite_eq_right ht, d.getLsbD_wires _ (by omega), ite_eq_left (List.any_eq_true.mpr ⟨l, hm, by simp⟩)]
          obtain ⟨e, he, h4, h5⟩ := d.at_before gap d.edge (hx' (t - g) (by omega))
          obtain ⟨h6, h7⟩ := Drawing.cell_before_edge he hm
          have := Cell.Shown.allows (h e _ ⟨h6, h4, h5⟩ l hm hs)
          rwa [h7] at this
    | succ j =>
        rw [Drawing.start_heardApart] at h2 h3
        have hj : j < d.heardClocks b c := by omega
        have ht : t = g + (x + j) := by omega
        subst ht
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, d.getLsbD_wires _ (by omega), ite_eq_left (List.any_eq_true.mpr ⟨l, hm, by simp⟩)]
        have ec : Line.cell { pin := l.pin, side := .hears, cells := l.cell 0 :: (List.range (d.heardClocks b c)).map (d.sureCell a b c l) } (j + 1) = d.sureCell a b c l j := by
          simp [Line.cell, List.getD, hj]
        rw [ec]
        -- how far the sender is, from the clock in which the edge is seen, and from the one before
        obtain ⟨up1, up2, -⟩ := hτ x j
        obtain ⟨-, -, dn2⟩ := hτ (x - 1) (j + 1)
        rw [show x - 1 + (j + 1) = x + j by omega] at dn2
        have before := hx' (x - 1) (by omega)
        obtain ⟨s, hs'⟩ : ∃ s, τ (x + j) = d.start gap d.edge + s := ⟨τ (x + j) - d.start gap d.edge, by omega⟩
        have lo : a * j < c * (s + 1) := Nat.lt_of_lt_of_le up2 (Nat.mul_le_mul_left c (by omega))
        have hi' : c * s < b * (j + 1) := by
          have : c * (s + 1) ≤ c * (τ (x + j) - τ (x - 1)) := Nat.mul_le_mul_left c (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        have hend : s < d.unit * (d.width - d.edge) := by
          refine Nat.lt_of_mul_lt_mul_left (a := c) (Nat.lt_of_lt_of_le hi' ?_)
          rw [Nat.mul_comm b]
          exact (Nat.le_div_iff_mul_le hb).mp hj
        refine Drawing.sureCell_allows hc lo hi' (Cell.Shown.allows (h _ _ ?_ l hm hs))
        rw [hs']
        exact Drawing.at_after hbr hw gap hend
  · show (if t < g then d.idle else d.wires (out (τ (t - g)))).getLsbD p = true
    have hno : ∀ l ∈ d.lines, l.pin ≠ p := fun l hm he => hn _ (List.mem_map.mpr ⟨l, hm, rfl⟩) rfl he
    by_cases ht : t < g
    · rw [ite_eq_left ht, d.getLsbD_idle hp, Bool.not_eq_true', List.any_eq_false]
      intro l hm
      simp [hno l hm]
    · rw [ite_eq_right ht, d.getLsbD_wires _ hp, ite_eq_right]
      intro ha
      obtain ⟨l, hm, he⟩ := List.any_eq_true.mp ha
      exact hno l hm (by simpa using he)

/-- **One drawing, two chips, two clocks.** The program loaded by `wa` meets the drawing `d` as the
sender of the words `fs`, and the one loaded by `wb` meets `d.heardApart` as a listener and receives
`rx`. Two copies of the Verilog are joined by the wires of the drawing, pin by pin, each wire with a
pull-up, and each has its own clock. The second one is switched on, and `g` of its clocks later the
first one: in clock `g + t` of the second one, the first one has done `τ t` clocks since then. Until
then the wires have the levels of the first column. The clocks drift apart by `a / c` to `b / c`.
The second one is switched on at least `k` of its clocks before the first one (`hk`), and in its
clock `g` the first one has not come to the first edge yet (`h0`). Then for every payload `β` the
second host finds exactly the words `rx` in its RX FIFOs when the drawing is over,
`d.heardClocks b c` of its clocks after the clock `g + n` in which its chip sees the first edge. -/
theorem Drawing.arrives_apart {d : Drawing} {k a b c : Nat} (hd : d.sends = true) (hc : 3 ≤ d.clocks fun _ => 0) (hc' : 3 ≤ (d.heardApart k a b c).clocks fun _ => 0) (h0a : 0 < a) (h0b : 0 < b)
    (h0c : 0 < c) {P : Nat} {wa wb : List (BitVec 7 × Word)} {sa sb : ChipState} {ma mb : Fin 3} {ka kb : Fin 16} {fs : List (Nat → Level)} {rx : List (Fin 3 × List (Nat → Level))}
    (ba : Boots wa sa) (bb : Boots wb sb) (ha : d.check P (switched sa ka) (fs.map fun f => (ma, f)) [] = true)
    (hb : (d.heardApart k a b c).check P (switched sb kb) [] rx = true) {g : Nat} (hk : k ≤ g) {τ : Nat → Nat} (hτ : Drift a b c τ) (h0 : τ 0 < d.start (fun _ => 0) d.edge) (β : Nat → Bool) :
    let sender := (onPins (sessionW wa ma (fs.map (wordOf β 32)) ka []) (d.clocks (fun _ => 0) - 3) (.stimulus [])).1
    ∃ n, (∀ i, i < n ↔ τ i < d.start (fun _ => 0) d.edge) ∧
      let T := g + n + d.heardClocks b c
      let wires := d.joined (fun t => outIn sender (onClock wa fs.length + τ t)) (onClock wb 0) g T
      ∀ x ∈ rx, rxOfR (onPins (sessionW wb mb [] kb []) (T - 3) (.stimulus wires)).2.1.chip x.1 = x.2.map (wordOf β 32) := by
  obtain ⟨⟨hw, hbr⟩, hl⟩ := Drawing.sends_iff.mp hd
  intro sender
  generalize hs1 : d.start (fun _ => 0) d.edge = s1 at *
  -- the sender comes to the first edge at some time
  obtain ⟨n, hn, hn'⟩ : ∃ n, s1 ≤ τ n ∧ ∀ y, y < n → ¬ s1 ≤ τ y := by
    refine first_of (P := fun n => s1 ≤ τ n) (c * (s1 + 1)) ?_
    have h1 := (hτ 0 (c * (s1 + 1))).2.1
    rw [Nat.zero_add] at h1
    have h2 : c * (s1 + 1) ≤ a * (c * (s1 + 1)) := Nat.le_mul_of_pos_left _ h0a
    have h3 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h2 h1)
    show s1 ≤ _
    omega
  have hn' : ∀ y, y < n → τ y < s1 := fun y hy => Nat.lt_of_not_le (hn' y hy)
  refine ⟨n, fun i => ⟨hn' i, fun hi => Nat.lt_of_not_le fun hge => ?_⟩, ?_⟩
  · have := (hτ n (i - n)).1
    rw [show n + (i - n) = i by omega] at this
    omega
  have n0 : 0 < n := Nat.pos_of_ne_zero fun e => by subst e; omega
  have hlen : (d.heardApart k a b c).clocks (fun _ => g + n - (k + 1)) = g + n + d.heardClocks b c :=
    (Drawing.start_heardApart d k a b c _ _).trans (by omega)
  have hquiet : d.Fits (fun _ => 0) β fun t => extAt [] (onClock wa fs.length + t) := by
    intro c t _
    exact ⟨fun l hm hs => absurd hs (hl l hm).1.1, fun p hp _ => by
      show (BitVec.allOnes 20).getLsbD p = true
      rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hp⟩
  have h1 := (Drawing.on_pins (sm := ma) ba hc ha (fun _ => 0) β (s := []) rfl hquiet).1
  subst hs1
  have h2 := h1.fits_apart hd hk h0b h0c hτ h0 hn hn'
  intro T wires x hx
  have hin : (d.heardApart k a b c).Fits (fun _ => g + n - (k + 1)) β fun t => extAt wires (onClock wb ([] : List (Nat → Level)).length + t) :=
    h2.congr fun t ht => d.extAt_joined (fun t => outIn sender (onClock wa fs.length + τ t)) (onClock wb 0) g (Nat.lt_of_lt_of_eq ht hlen)
  have h3 := (Drawing.on_pins (sm := mb) (fs := []) bb hc' hb (fun _ => g + n - (k + 1)) β (s := wires) (d.highUntil_joined _ _ _ _) hin).2 x hx
  rw [hlen] at h3
  exact h3

/-- **Two chips on the wires of the picture, each with its own clock** (`Drawing.arrives_apart`).
`wa` loads the program that shows the picture, and `wb` one that only listens, in two copies of the
Verilog. The listener is switched on, and `g` of its clocks later the sender, which has done `τ t`
of its own clocks when the listener does its clock `g + t`. `g` is at least `lead`, and `τ 0` is
before the first edge of the picture. In every stretch in which the listener does `j` clocks, the
sender does more than `a / c * j - 1` and fewer than `b / c * j + 1` (`Drift`). Then for every
payload `β` the listener's host finds the words `rx` in its RX FIFO when the picture is over,
counted by the listener from the clock in which it sees the first edge, and every payload bit that
the sender's host has sent is in one of them. -/
def Piece.ArrivesApart (x : Piece) (wa wb : List (BitVec 7 × Word)) (lead a b c : Nat) (rx : List (Nat → Level)) : Prop :=
  (∀ i ∈ bitsIn x.tx, i ∈ bitsIn rx) ∧ ∀ (g : Nat) (τ : Nat → Nat) (β : Nat → Bool), lead ≤ g → Drift a b c τ → τ 0 < x.d.start (fun _ => 0) x.d.edge →
    let sender := (onPins (sessionW wa 0 (x.tx.map (wordOf β 32)) 1 []) (x.d.clocks (fun _ => 0) - 3) (.stimulus [])).1
    ∃ n, (∀ i, i < n ↔ τ i < x.d.start (fun _ => 0) x.d.edge) ∧
      let T := g + n + x.d.heardClocks b c
      let wires := x.d.joined (fun t => outIn sender (onClock wa x.tx.length + τ t)) (onClock wb 0) g T
      rxOfR (onPins (sessionW wb 0 [] 1 []) (T - 3) (.stimulus wires)).2.1.chip 0 = rx.map (wordOf β 32)

/-- `Piece.ArrivesApart` for two programs that have been checked: `ha` against the picture, and `h`
against what a listener with its own clock can rely on. -/
theorem Piece.arrives_apart {x : Piece} {P lead a b c : Nat} {wa wb : List (BitVec 7 × Word)} {sa sb : ChipState} {rx : List (Nat → Level)} (ba : Boots wa sa) (bb : Boots wb sb)
    (hd : (x.d.sends && decide (3 ≤ (x.d.clocks fun _ => 0) ∧ 3 ≤ ((x.d.heardApart lead a b c).clocks fun _ => 0) ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ ∀ i ∈ bitsIn x.tx, i ∈ bitsIn rx)) = true)
    (ha : x.d.check P (switched sa 1) (x.tx.map fun f => (0, f)) [] = true) (h : (x.d.heardApart lead a b c).check P (switched sb 1) [] [(0, rx)] = true) :
    x.ArrivesApart wa wb lead a b c rx := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨h1, h2, h3, h0a, h0b, h0c, h4⟩ := hd
  refine ⟨h4, fun g τ β hg hτ h0 => ?_⟩
  obtain ⟨n, hn, h⟩ := Drawing.arrives_apart (ma := 0) (mb := 0) (ka := 1) (kb := 1) h1 h2 h3 h0a h0b h0c ba bb ha h hg hτ h0 β
  exact ⟨n, hn, h _ (List.mem_singleton.mpr rfl)⟩

end Wave
