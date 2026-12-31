import Wave.Sound
import Rtl.Boot
import Corollary.Proofs.Can

/-!
# Checking waveforms at the RTL pins

`Drawing.sound` is about the model of the chip. `Drawing.on_pins` carries it over to the Verilog in
`src/`, as Yosys reads it (`Rtl`). From reset, the host loads a program over the SPI pins, queues
words and switches the machine on. From that clock on the output pins do what is drawn, for every
payload and every waveform on the input pins that is high until then and fits the drawing from there
on.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs Corollary.Programs Rtl Rtl.Chip

/-- The outputs in clock `t` of a list of outputs, one for each clock. -/
def outIn (outs : List ChipOut) (t : Nat) : ChipOut := outs[t]?.getD ⟨0, 0, 0⟩

/-- A column is over before any later one begins. -/
theorem Drawing.start_le (d : Drawing) (gap : Nat → Nat) {c n : Nat} (h : c < n) : d.start gap (c + 1) ≤ d.start gap n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hc : c = n
      · subst hc; exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- Breaks only make a drawing longer. -/
theorem Drawing.clocks_le (d : Drawing) (gap : Nat → Nat) : d.clocks (fun _ => 0) ≤ d.clocks gap := by
  have h : ∀ c, d.start (fun _ => 0) c ≤ d.start gap c := by
    intro c
    induction c with
    | zero => exact Nat.le_refl _
    | succ c ih => rw [Drawing.start, Drawing.start, d.len_eq gap]; omega
  exact h _

/-- The stimulus with its clocks counted from clock `k` on has the same levels at the pads, `k`
clocks earlier. -/
theorem extAt_later (s : List (Nat × BitVec 20)) (k c : Nat) : extAt (s.map fun x => (x.1 - k, x.2)) c = extAt s (k + c) := by
  have h : (s.map fun x => (x.1 - k, x.2)).filter (fun (c', _) => c' ≤ c) = (s.filter fun (c', _) => c' ≤ k + c).map fun x => (x.1 - k, x.2) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp, decide_eq_decide]
    omega
  simp only [extAt, h, List.foldl_map]

/-- Entry `t` of the list that `runCollect` makes is what the chip puts out in clock `t` of the run. -/
theorem runCollect_out (st : ChipState) (env : Env) {n t : Nat} (ht : t < n) :
    (runCollect st env n).1[t]? = some ((World.mk st env .idle).run t).2.st.outputs := by
  rw [Lanes.runCollect_eq]
  have key : ∀ n, t < n → ((World.mk st env .idle).run n).1[t]? = some (((World.mk st env .idle).run t).2.next t).1 ∧
      ((World.mk st env .idle).run n).1.length = n := by
    have len : ∀ n, ((World.mk st env .idle).run n).1.length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [World.run, List.length_append, ih]; rfl
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
        intro h
        refine ⟨?_, len _⟩
        rw [World.run]
        by_cases hn : t = n
        · subst hn
          rw [List.getElem?_append_right (by rw [len]; exact Nat.le_refl _), len, Nat.sub_self]; rfl
        · rw [List.getElem?_append_left (by rw [len]; omega)]
          exact (ih (by omega)).1
  rw [List.getElem?_map, (key n ht).1]
  rfl

/-- `switched` in the form that the theorems about the pins use. -/
theorem switched_eq (st : ChipState) (mask : Nat) :
    switched st mask = enable (withSync (UartTx.idlePads st.outputs) (UartTx.idlePads st.outputs) st) mask := rfl

/-- **A drawing, on the Verilog.** From reset, the host sends over the SPI pins the writes `ws` that
load the chip `st`, then the words `fs` for machine `sm`, which depend on the payload `β`, and then
it switches the machines of `mask` on. If the check of the drawing succeeds, then for every payload,
all lengths of the breaks and every waveform on the input pins that is high until the machines are
on and then fits the drawing, the output pins show the drawing, and at its end the RX FIFOs named in
`rx` hold exactly the words given there. -/
theorem Drawing.on_pins {d : Drawing} {P : Nat} {ws : List (BitVec 7 × Word)} {st : ChipState} {sm : Fin 3} {mask : Fin 16}
    {fs : List (Nat → Level)} {rx : List (Fin 3 × List (Nat → Level))} (hb : Boots ws st) (hc : 3 ≤ d.clocks fun _ => 0)
    (h : d.check P (switched st mask) (fs.map fun f => (sm, f)) rx = true) (gap : Nat → Nat) (β : Nat → Bool)
    {s : List (Nat × BitVec 20)} (hs : highUntil (onClock ws fs.length) s = true)
    (hin : d.Fits gap β fun t => extAt s (onClock ws fs.length + t)) :
    let r := onPins (sessionW ws sm (fs.map (wordOf β 32)) mask []) (d.clocks gap - 3) (.stimulus s)
    d.Shows gap β (fun t => outIn r.1 (onClock ws fs.length + t)) ∧ ∀ x ∈ rx, rxOfR r.2.1.chip x.1 = x.2.map (wordOf β 32) := by
  have hsize : (withSync (UartTx.idlePads st.outputs) (UartTx.idlePads st.outputs) st).sms.size = numSM := (atRest_iff.mp hb.rest).1
  have hF : (switched st mask).sms.size = numSM := by rw [switched_eq, enable_eq hsize]; exact hsize
  have hL := hb.sync (UartTx.idlePads st.outputs) (UartTx.idlePads st.outputs)
  have hS := ready_eq sm mask (fs.map (wordOf β 32)) hsize
  have hlen : (fs.map (wordOf β 32)).length = fs.length := List.length_map ..
  have hc : 3 ≤ d.clocks gap := Nat.le_trans hc (d.clocks_le gap)
  have key := onPins_stim hL sm.isLt (fs.map (wordOf β 32)) mask (d.clocks gap - 3) (s := s)
    (s' := s.map fun x => (x.1 - onClock ws fs.length, x.2))
    (by rw [hlen]; exact hs) (by rw [hlen]) rfl (settles_sync _ _ _ _ _ _)
  rw [show 3 + (d.clocks gap - 3) = d.clocks gap by omega, hlen, hS] at key
  have hsound := Drawing.sound hF h gap β (sched := s.map fun x => (x.1 - onClock ws fs.length, x.2))
    (by intro c t ht; have := hin c t ht; simp only [extAt_later] at this ⊢; exact this) (w := _) rfl
  rw [List.foldl_map] at hsound
  rw [List.foldl_map] at key
  have hl := hL.length fs.length (withSync (UartTx.idlePads st.outputs) (UartTx.idlePads st.outputs) st).outputs
  refine ⟨fun c t ht l hl' hsd => ?_, fun x hx => ?_⟩
  · have h1 := hsound.1 c t ht l hl' hsd
    have ht' : t < d.clocks gap := Nat.lt_of_lt_of_le ht.2.2 (d.start_le gap ht.1)
    simp only
    rw [outIn, key.1, List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq hl) (Nat.le_add_right _ _)), hl, Nat.add_sub_cancel_left,
      runCollect_out _ _ ht', Option.getD_some]
    exact h1
  · rw [key.2.1 x.1, Lanes.runCollect_eq]
    exact hsound.2 x hx

/-! ## There is such an input -/

/-- The premises of `Drawing.on_pins` about the input can be met: for every payload and all lengths
of the breaks there is a waveform that is high for the first `K` clocks and then fits the
drawing. -/
theorem Drawing.exists_input {d : Drawing} (h : d.possible = true) (gap : Nat → Nat) (β : Nat → Bool) (K : Nat) :
    ∃ s, highUntil K s = true ∧ d.Fits gap β fun t => extAt s (K + t) := by
  -- the level of a pin in a column, the column of a clock
  let level := fun (c p : Nat) => match d.lines.find? fun l => decide (l.side = .hears ∧ l.pin = p) with
    | some l => (l.cell c).level 0
    | none => .const true
  let col := fun t => ((List.range d.width).find? fun c => decide (t < d.start gap (c + 1))).getD 0
  let lvl := fun t => wordOf β 20 (level (col t))
  refine ⟨everyCycle (fun t => if t < K then BitVec.allOnes 20 else lvl (t - K)) (K + d.clocks gap), ?_, fun c t ht => ?_⟩
  · rw [highUntil, everyCycle, List.all_map, List.all_eq_true]
    intro t _
    by_cases hK : t < K
    · simp [Function.comp, hK]
    · simp [Function.comp, Nat.le_of_not_lt hK]
  · have ht' : t < d.clocks gap := Nat.lt_of_lt_of_le ht.2.2 (d.start_le gap ht.1)
    have hc : col t = c := by
      show ((List.range d.width).find? _).getD 0 = c
      rw [List.find?_range_eq_some.mpr ⟨by simpa using ht.2.2, List.mem_range.mpr ht.1, fun j hj => by
        have := d.start_le gap hj
        have := ht.2.1
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        omega⟩]
      rfl
    have e : extAt (everyCycle (fun t => if t < K then BitVec.allOnes 20 else lvl (t - K)) (K + d.clocks gap)) (K + t) = wordOf β 20 (level c) := by
      rw [extAt_everyCycle _ _ _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      show wordOf β 20 (level (col t)) = _
      rw [hc]
    simp only [e]
    constructor
    · intro l hl hs
      have h1 := List.all_eq_true.mp h l hl
      simp only [hs, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [getLsbD_wordOf _ _ h1.1]
      show (l.cell c).Allows β (Level.at β (match d.lines.find? fun l' => decide (l'.side = .hears ∧ l'.pin = l.pin) with
        | some l => (l.cell c).level 0
        | none => .const true))
      cases hf : d.lines.find? fun l' => decide (l'.side = .hears ∧ l'.pin = l.pin) with
      | none => exact absurd (List.find?_eq_none.mp hf l hl) (by simp [hs])
      | some l' =>
          have h2 := List.find?_some hf
          have h3 := List.all_eq_true.mp h1.2 l' (List.mem_of_find?_eq_some hf)
          simp only [h2, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
          have h4 : l'.cell c = l.cell c := by rw [Line.cell, Line.cell, h3]
          simp only [h4]
          cases l.cell c <;> simp [Cell.level, Cell.Allows, Level.at]
    · intro p hp hn
      rw [getLsbD_wordOf _ _ hp]
      show Level.at β (match d.lines.find? fun l' => decide (l'.side = .hears ∧ l'.pin = p) with
        | some l => (l.cell c).level 0
        | none => .const true) = true
      rw [List.find?_eq_none.mpr fun l hl => by simpa using fun hs => hn l hl hs]
      rfl

end Wave
