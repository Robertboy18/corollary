import Wave.Pins

/-!
# One drawing for both ends of a link

`Drawing.heard` views the wires from the receiver’s side. The first column allows a break because
the sender can start later. `Drawing.arrives` connects two copies of the RTL. If both programs pass
their checks, every payload arrives regardless of how long the sender waits.

The listener has to be switched on `k` clocks before the first cell or earlier. The sender may have
clocks of its own there, so with `k ≤ d.lead` both may start in the same clock.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs Corollary.Programs Rtl Rtl.Chip

/-- The drawing for the chip at the far end of the wires, which is switched on `k` clocks before
the first cell, or earlier. -/
def Drawing.heard (d : Drawing) (k : Nat) : Drawing := { d with lead := k, breaks := [0], lines := d.lines.map fun l => { l with side := .hears } }

/-- The level is right for the cell, whatever the payload is. -/
def Cell.steady (x : Cell) (v : Bool) : Bool :=
  match x with
  | .free => true
  | .low => !v
  | .high | .float => v
  | .bit _ _ => false

/-- A level that is `steady` for a cell fits it for every payload. -/
theorem Cell.steady_allows {x : Cell} {v : Bool} (h : x.steady v = true) (β : Nat → Bool) : x.Allows β v := by
  cases x <;> simp_all [Cell.steady, Cell.Allows]

/-- The wires in the first column: low where a line is low, and high elsewhere. -/
def Drawing.idle (d : Drawing) : BitVec 20 := wordOf (fun _ => false) 20 fun p => .const (!d.lines.any fun l => decide (l.pin = p ∧ l.cell 0 = .low))

/-- In `idle` a wire is low if the drawing begins with a low level on it, and high otherwise. -/
theorem Drawing.getLsbD_idle (d : Drawing) {p : Nat} (hp : p < 20) :
    d.idle.getLsbD p = !d.lines.any fun l => decide (l.pin = p ∧ l.cell 0 = .low) := by
  rw [Drawing.idle, getLsbD_wordOf _ _ hp]; rfl

/-- The drawing can be the sending end: the chip acts on every line and waits for nothing, the lines
are on pins that are inputs too, and the first column has no payload bit. -/
def Drawing.sends (d : Drawing) : Bool :=
  decide (0 < d.width) && d.breaks.isEmpty && d.lines.all fun l => !decide (l.side = .hears) && decide (l.pin < 8) && (l.cell 0).steady (d.idle.getLsbD l.pin)

/-- What `Drawing.sends` says, as a statement, line by line. -/
theorem Drawing.sends_iff {d : Drawing} : d.sends = true ↔ (0 < d.width ∧ d.breaks = []) ∧
    ∀ l ∈ d.lines, (l.side ≠ .hears ∧ l.pin < 8) ∧ (l.cell 0).steady (d.idle.getLsbD l.pin) = true := by
  simp [Drawing.sends]

/-- The level of a wire with a pull-up when the chip `o` is the only one that drives it. -/
def wireLevel (o : ChipOut) (p : Nat) : Bool := (pinDrive p o).getD true

/-- The levels at the second chip. Pin `p` is joined to pin `p` of the first one if the drawing has
a line for it, and is high if not. -/
def Drawing.wires (d : Drawing) (o : ChipOut) : BitVec 20 :=
  wordOf (fun _ => false) 20 fun p => .const (if d.lines.any (·.pin = p) then wireLevel o p else true)

/-- A pin of the second chip has the level of its wire if the drawing has a line for it, and is high
otherwise. -/
theorem Drawing.getLsbD_wires (d : Drawing) (o : ChipOut) {p : Nat} (hp : p < 20) :
    (d.wires o).getLsbD p = if d.lines.any (·.pin = p) then wireLevel o p else true := by
  rw [Drawing.wires, getLsbD_wordOf _ _ hp]; rfl

/-- What one side shows is what the other side is promised. -/
theorem Cell.Shown.allows {β : Nat → Bool} {s : Side} {x : Cell} {o : ChipOut} {p : Nat} (h : x.Shown β s (pinDrive p o)) :
    x.Allows β (wireLevel o p) := by
  unfold wireLevel
  cases x with
  | free => exact True.intro
  | low => simp only [Cell.Shown] at h; simp only [Cell.Allows, h, Option.getD_some]
  | float => simp only [Cell.Shown] at h; simp only [Cell.Allows, h, Option.getD_none]
  | high =>
      simp only [Cell.Shown] at h
      by_cases hs : s = .pulls <;> simp [Cell.Allows, h, hs]
  | bit i inv =>
      simp only [Cell.Shown] at h
      simp only [Cell.Allows, h]
      by_cases hs : s = .pulls ∧ (β i ^^ inv) = true
      · rw [ite_eq_left hs]; exact hs.2.symm
      · rw [ite_eq_right hs]; rfl

/-- The columns for the other end: the first one lasts until the sender has started and has shown
it. -/
theorem Drawing.start_heard {d : Drawing} (h : d.breaks = []) (gap : Nat → Nat) {k g : Nat} (hk : k ≤ d.lead + g) :
    ∀ c, (d.heard k).start (fun _ => d.lead + g - k) c = d.start gap c + if c = 0 then 0 else g
  | 0 => by simp [Drawing.start]
  | c + 1 => by
      rw [Drawing.start, Drawing.start, Drawing.start_heard h gap hk c]
      have e : (d.heard k).len (fun _ => d.lead + g - k) c = d.len gap c + if c = 0 then g else 0 := by
        by_cases hc : c = 0 <;> simp [Drawing.len, Drawing.heard, h, hc] <;> omega
      rw [e]
      by_cases hc : c = 0 <;> simp [hc] <;> omega

/-- The wires of a chip that shows the drawing fit its other side, when the sender starts `g` clocks
later and the wires are idle until then. -/
theorem Drawing.Shows.fits {d : Drawing} (hd : d.sends = true) {gap : Nat → Nat} {β : Nat → Bool} {out : Nat → ChipOut} (h : d.Shows gap β out) {k g : Nat}
    (hk : k ≤ d.lead + g) :
    (d.heard k).Fits (fun _ => d.lead + g - k) β fun t => if t < g then d.idle else d.wires (out (t - g)) := by
  obtain ⟨⟨-, hb⟩, hl⟩ := Drawing.sends_iff.mp hd
  intro c t hat
  obtain ⟨h1, h2, h3⟩ := hat
  rw [Drawing.start_heard hb gap hk] at h2 h3
  have h3 : t < d.start gap (c + 1) + g := by simpa using h3
  refine ⟨fun l' hl' _ => ?_, fun p hp hn => ?_⟩
  · obtain ⟨l, hm, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨⟨hs, hp⟩, h0⟩ := hl l hm
    show (l.cell c).Allows β ((if t < g then d.idle else d.wires (out (t - g))).getLsbD l.pin)
    by_cases ht : t < g
    · have hc : c = 0 := by
        by_cases hc : c = 0
        · exact hc
        · rw [ite_eq_right hc] at h2; omega
      subst hc
      rw [ite_eq_left ht]
      exact Cell.steady_allows h0 β
    · rw [ite_eq_right ht, d.getLsbD_wires _ (by omega), ite_eq_left (List.any_eq_true.mpr ⟨l, hm, by simp⟩)]
      have hat : d.At gap c (t - g) := by
        refine ⟨h1, ?_, by omega⟩
        by_cases hc : c = 0
        · subst hc; exact Nat.zero_le _
        · rw [ite_eq_right hc] at h2; omega
      exact Cell.Shown.allows (h c (t - g) hat l hm hs)
  · show (if t < g then d.idle else d.wires (out (t - g))).getLsbD p = true
    have hno : ∀ l ∈ d.lines, l.pin ≠ p := fun l hm he => hn { l with side := .hears } (List.mem_map.mpr ⟨l, hm, rfl⟩) rfl he
    by_cases ht : t < g
    · rw [ite_eq_left ht, d.getLsbD_idle hp, Bool.not_eq_true', List.any_eq_false]
      intro l hm
      simp [hno l hm]
    · rw [ite_eq_right ht, d.getLsbD_wires _ hp, ite_eq_right]
      intro ha
      obtain ⟨l, hm, he⟩ := List.any_eq_true.mp ha
      exact hno l hm (by simpa using he)

/-- The levels at the second chip, for `n` clocks from the clock `on` in which it's switched on.
Before that they are high. The first chip is switched on `g` clocks later. Until then the wires are
idle, and from then on it has the outputs `out`. -/
def Drawing.joined (d : Drawing) (out : Nat → ChipOut) (on g n : Nat) : List (Nat × BitVec 20) :=
  everyCycle (fun t => if t < on then BitVec.allOnes 20 else if t < on + g then d.idle else d.wires (out (t - (on + g)))) (on + n)

/-- What the second chip gets from the clock on in which it's switched on. -/
theorem Drawing.extAt_joined (d : Drawing) (out : Nat → ChipOut) (on g : Nat) {n t : Nat} (ht : t < n) :
    extAt (d.joined out on g n) (on + t) = if t < g then d.idle else d.wires (out (t - g)) := by
  rw [Drawing.joined, extAt_everyCycle _ _ _ (by omega), ite_eq_right (by omega)]
  by_cases h : t < g
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h, show on + t - (on + g) = t - g by omega]

/-- Until the second chip is switched on, its pins are high. -/
theorem Drawing.highUntil_joined (d : Drawing) (out : Nat → ChipOut) (on g n : Nat) : highUntil on (d.joined out on g n) = true := by
  rw [highUntil, Drawing.joined, everyCycle, List.all_map, List.all_eq_true]
  intro t _
  by_cases h : t < on
  · simp [Function.comp, h]
  · simp [Function.comp, Nat.le_of_not_lt h]

/-- Whether levels fit a drawing depends only on the clocks of the drawing. -/
theorem Drawing.Fits.congr {d : Drawing} {gap : Nat → Nat} {β : Nat → Bool} {lvl lvl' : Nat → BitVec 20} (h : d.Fits gap β lvl)
    (he : ∀ t, t < d.clocks gap → lvl' t = lvl t) : d.Fits gap β lvl' := by
  intro c t ht
  have h1 := h c t ht
  rw [← he t (Nat.lt_of_lt_of_le ht.2.2 (d.start_le gap ht.1))] at h1
  exact h1

/-- **One drawing, two chips.** The program loaded by `wa` meets the drawing `d` as the sender of
the words `fs`, and the one loaded by `wb` meets its other side and receives `rx`. Two copies of the
Verilog are joined by the wires of the drawing, pin by pin, each wire with a pull-up. The second one
is switched on, and `g` clocks later the first one. Until then the wires have the levels of the
first column. So the second one is on `d.lead + g` clocks before the first cell, and it needs `k`
(`hk`). Then for every payload `β` the second host finds exactly the words `rx` in its RX FIFOs when
the drawing is over. -/
theorem Drawing.arrives {d : Drawing} {k : Nat} (hd : d.sends = true) (hc : 3 ≤ d.clocks fun _ => 0) (hc' : 3 ≤ (d.heard k).clocks fun _ => 0) {P : Nat}
    {wa wb : List (BitVec 7 × Word)} {sa sb : ChipState} {ma mb : Fin 3} {ka kb : Fin 16} {fs : List (Nat → Level)} {rx : List (Fin 3 × List (Nat → Level))}
    (ba : Boots wa sa) (bb : Boots wb sb) (ha : d.check P (switched sa ka) (fs.map fun f => (ma, f)) [] = true)
    (hb : (d.heard k).check P (switched sb kb) [] rx = true) {g : Nat} (hk : k ≤ d.lead + g) (β : Nat → Bool) :
    let sender := (onPins (sessionW wa ma (fs.map (wordOf β 32)) ka []) (d.clocks (fun _ => 0) - 3) (.stimulus [])).1
    let wires := d.joined (fun t => outIn sender (onClock wa fs.length + t)) (onClock wb 0) g (d.clocks (fun _ => 0) + g)
    ∀ x ∈ rx, rxOfR (onPins (sessionW wb mb [] kb []) (d.clocks (fun _ => 0) + g - 3) (.stimulus wires)).2.1.chip x.1 = x.2.map (wordOf β 32) := by
  obtain ⟨⟨hw, hbr⟩, hl⟩ := Drawing.sends_iff.mp hd
  have hlen : (d.heard k).clocks (fun _ => d.lead + g - k) = d.clocks (fun _ => 0) + g :=
    (Drawing.start_heard hbr (fun _ => 0) hk d.width).trans (by simp [Drawing.clocks, Nat.ne_of_gt hw])
  have hquiet : d.Fits (fun _ => 0) β fun t => extAt [] (onClock wa fs.length + t) := by
    intro c t _
    exact ⟨fun l hm hs => absurd hs (hl l hm).1.1, fun p hp _ => by
      show (BitVec.allOnes 20).getLsbD p = true
      rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hp⟩
  have h1 := (Drawing.on_pins (sm := ma) ba hc ha (fun _ => 0) β (s := []) rfl hquiet).1
  have h2 := h1.fits hd hk
  intro sender wires x hx
  have hin : (d.heard k).Fits (fun _ => d.lead + g - k) β fun t => extAt wires (onClock wb ([] : List (Nat → Level)).length + t) :=
    h2.congr fun t ht => d.extAt_joined (fun t => outIn sender (onClock wa fs.length + t)) (onClock wb 0) g (Nat.lt_of_lt_of_eq ht hlen)
  have h3 := (Drawing.on_pins (sm := mb) (fs := []) bb hc' hb (fun _ => d.lead + g - k) β (s := wires) (d.highUntil_joined _ _ _ _) hin).2 x hx
  rw [hlen] at h3
  exact h3

end Wave
