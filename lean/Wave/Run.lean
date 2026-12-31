import Wave.Mix
import Corollary.Lanes.Check
import Corollary.Proofs.Drives

/-!
# Combining complete runs

`Chip.advance` is one clock of the chip in every lane, with given levels on the pads. It gives up if
the lanes aren't all steered the same way. `runRows` runs it along a list of *rows*. A row fixes the
levels from outside for some clocks, and it says which outputs matter (`mask`) and what they have to
be (`want`). The levels and `want` may differ from lane to lane.

`runRows_sound` is what a run that succeeds tells us. Take any odd set of lanes, start the model of
the chip in the mix of their start states, and give it the mix of their levels (a mix is the
exclusive or, see `Wave.Mix`). Then the outputs under the mask are the mix of `want` on every clock,
and the model ends in the mix of the end states. `runMarked_stretch` adds that marked rows may last
any number of clocks longer.
-/

namespace Corollary.Lanes

/-- The chip whose data are the mixes of the lanes `S`. What a run doesn't change comes from `F`. -/
def Chip.mix (F : ChipState) (S : List Nat) (c : Chip) : ChipState :=
  { F with sms := #[c.m0.mix S, c.m1.mix S, c.m2.mix S], shared := c.sh.mix S
           sync1 := Wave.mix 20 S c.sync1, sync2 := Wave.mix 20 S c.sync2 }

end Corollary.Lanes

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs

/-- The chip outputs as one word: bits 0 to 14 the driven values of the pins, bits 15 to 22 the
output enables of pins 0 to 7. -/
def outBits (o : ChipOut) : BitVec 23 := o.uioOe ++ (o.uoOut ++ o.uioOut)

/-! ## What the machines see and what the chip shows -/

section Correct

variable {n : Nat} {S : List Nat} (hS : Odd n S)
include hS

/-- What the machines see on the pins, mixed, is what the machines of the mixed chip see. -/
theorem view_mix (F : ChipState) (c : Chip) : Wave.mix 32 S (c.view (ones n) F) = (c.mix F S).pinsView := by
  have key : ∀ a b c a' b' c' k p e : Bool, ((((a ^^ (b ^^ c)) ^^ k) && p) || ((a' ^^ (b' ^^ c')) && (e && !p))) =
      ((((a ^^ k) && p) || (a' && (e && !p))) ^^ ((((b ^^ k) && p) || (b' && (e && !p))) ^^ (((c ^^ k) && p) || (c' && (e && !p))))) := by
    decide
  refine hS.map₂ (f := fun (s : BitVec 20) (o : Word) => ((s ^^^ F.gpio.inInv).setWidth 32 &&& Corollary.Pins.padReadable) |||
    (o &&& (Corollary.Pins.existing &&& ~~~Corollary.Pins.padReadable))) ?_ fun a ha => Chip.view_at ha F c
  intro x y z x' y' z'
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  exact key _ _ _ _ _ _ _ _ _

omit hS in
/-- What the chip shows for the pin registers `o` and `d`. -/
def shown (F : ChipState) (o d : Word) : ChipOut where
  uioOut := o.extractLsb' 0 8 ^^^ F.gpio.outInv.extractLsb' 0 8
  uioOe := d.extractLsb' 0 8 ^^^ F.gpio.oeInv
  uoOut := o.extractLsb' 8 7 ^^^ F.gpio.outInv.extractLsb' 8 7

omit hS in
/-- Bit `i` of what the chip shows, in the numbering of `outBits`: for `i` below 15 it's the level
of pin `i`, inverted if the chip is told to, and above that it's the direction of pin `i - 15`, in
the same way. -/
theorem getLsbD_shown (F : ChipState) (o d : Word) {i : Nat} (hi : i < 23) : (outBits (shown F o d)).getLsbD i =
    if i < 15 then (o.getLsbD i ^^ F.gpio.outInv.getLsbD i) else (d.getLsbD (i - 15) ^^ F.gpio.oeInv.getLsbD (i - 15)) := by
  simp only [outBits, shown, BitVec.getLsbD_append, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8, show i < 7 + 8 by omega]
  · by_cases h15 : i < 15
    · simp [h8, h15, show i - 8 < 7 by omega, show 8 + (i - 8) = i by omega]
    · simp [h15, show i - 15 < 8 by omega]

/-- What the lanes show, mixed, is what the mixed chip shows. -/
theorem outs_mix (F : ChipState) (c : Chip) : Wave.mix 23 S (c.outs (ones n) F) = outBits (c.mix F S).outputs := by
  refine hS.map₂ (f := fun o d : Word => outBits (shown F o d)) ?_ ?_
  · intro x y z x' y' z'
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, getLsbD_shown F _ _ hi, getLsbD_shown F _ _ hi, getLsbD_shown F _ _ hi,
      getLsbD_shown F _ _ hi]
    split <;> rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor] <;> exact affine_bool (· ^^ _) _ _ _
  · intro a ha
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_get, testBit_outs ha F c hi, getLsbD_shown F _ _ hi]
    simp [hi]

/-! ## The pads -/

omit hS in
/-- The exclusive or of a truth value over the lanes `S`. -/
def parity (S : List Nat) (f : Nat → Bool) : Bool := S.foldr (fun a b => f a ^^ b) false

omit hS in
/-- Bit `i` of a mix is the parity of bit `i` over its lanes. -/
theorem getLsbD_mix (w X i : Nat) : ∀ S : List Nat,
    (Wave.mix w S X).getLsbD i = (decide (i < w) && parity S fun a => X.testBit (64 * a + i))
  | [] => by simp [mix, parity]
  | a :: S => by
      rw [mix_cons, BitVec.getLsbD_xor, getLsbD_get, getLsbD_mix w X i S]
      simp only [parity, List.foldr_cons]
      cases decide (i < w) <;> simp

/-- The parity depends only on the lanes below `n`. -/
theorem parity_congr {f g : Nat → Bool} (h : ∀ a, a < n → f a = g a) : parity S f = parity S g := by
  induction hS with
  | one ha => simp [parity, h _ ha]
  | more ha hb _ ih => simp only [parity, List.foldr_cons, h _ ha, h _ hb] at ih ⊢; rw [ih]

/-- If every lane has the value `v`, so has the parity, because the number of lanes is odd. -/
theorem parity_const {f : Nat → Bool} {v : Bool} (h : ∀ a, a < n → f a = v) : parity S f = v := by
  induction hS with
  | one ha => simp [parity, h _ ha]
  | more ha hb _ ih => simp only [parity, List.foldr_cons, h _ ha, h _ hb] at ih ⊢; rw [ih]; cases v <;> rfl

/-- Choosing between two levels passes through the mix if the choice is the same in every lane, or
if the two levels differ in every lane or in none. -/
theorem parity_select {o x e : Nat → Bool} (h : (∃ v, ∀ a, a < n → o a = v) ∨ ∃ d, ∀ a, a < n → (x a ^^ e a) = d) :
    parity S (fun a => if o a then x a else e a) = if parity S o then parity S x else parity S e := by
  rcases h with ⟨v, hv⟩ | ⟨d, hd⟩
  · rw [parity_const hS hv, parity_congr hS (g := fun a => if v then x a else e a) fun a ha => by rw [hv a ha]]
    cases v <;> rfl
  · have hx : ∀ a, a < n → x a = (e a ^^ d) := fun a ha => by rw [← hd a ha]; cases x a <;> cases e a <;> rfl
    have bits : ∀ e1 e2 p o1 o2 q d : Bool,
        ((if o1 = true then e1 ^^ d else e1) ^^ ((if o2 = true then e2 ^^ d else e2) ^^ (p ^^ (q && d)))) =
          ((e1 ^^ (e2 ^^ p)) ^^ ((o1 ^^ (o2 ^^ q)) && d)) ∧
        ((e1 ^^ d) ^^ ((e2 ^^ d) ^^ (p ^^ d))) = ((e1 ^^ (e2 ^^ p)) ^^ d) := by decide
    have key : ∀ T : List Nat, Odd n T → parity T (fun a => if o a then x a else e a) = (parity T e ^^ (parity T o && d)) ∧
        parity T x = (parity T e ^^ d) := by
      intro T hT
      induction hT with
      | one ha => simp only [parity, List.foldr_cons, List.foldr_nil, hx _ ha]; cases o _ <;> cases d <;> simp
      | @more a b T ha hb hT ih =>
          simp only [parity, List.foldr_cons, hx _ ha, hx _ hb] at ih ⊢
          rw [ih.1, ih.2]
          exact ⟨(bits _ _ _ _ _ _ _).1, (bits _ _ _ false false false _).2⟩
    rw [(key S hS).1, (key S hS).2]
    cases parity S o <;> cases d <;> simp

omit hS in
/-- Whether for every pin the lanes agree on the output enable, or on whether the level driven and
the level from outside differ. -/
def steadyPads (u E X : Nat) : Bool :=
  decide ((X >>> 15) &&& rep u (0xFF : Word) = ((X >>> 15) &&& rep u (0xFF : Word)) % 2 ^ 32 * u) ||
    (List.range 8).all fun i => (sameFlag u (X >>> (15 + i))).isSome || (sameFlag u ((X ^^^ E) >>> i)).isSome

omit hS in
/-- What `steadyPads` says about pin `i`: its output enable is the same in all lanes, or the level
driven and the level from outside differ in all lanes or in none. -/
theorem steadyPads_spec {E X : Nat} (h : steadyPads (ones n) E X = true) {i : Nat} (hi : i < 8) :
    (∃ v, ∀ a, a < n → X.testBit (64 * a + (15 + i)) = v) ∨
      ∃ d, ∀ a, a < n → (X.testBit (64 * a + i) ^^ E.testBit (64 * a + i)) = d := by
  have hf : ∀ L k a : Nat, flag (L >>> k) a = L.testBit (64 * a + k) := fun L k a => by
    rw [flag, Nat.testBit_shiftRight, Nat.add_comm]
  simp only [steadyPads, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · refine .inl ⟨(BitVec.ofNat 32 ((X >>> 15) &&& rep (ones n) (0xFF : Word))).getLsbD i, fun a ha => ?_⟩
    have h2 : ∀ i, i < 8 → (0xFF : Word).getLsbD i = true := by decide
    have hs : same (ones n) ((X >>> 15) &&& rep (ones n) (0xFF : Word)) = some (BitVec.ofNat 32 ((X >>> 15) &&& rep (ones n) (0xFF : Word))) := by
      unfold same; rw [ite_eq_left h]
    have := congrArg (·.getLsbD i) (same_spec hs a ha)
    simp only [getLsbD_get, Nat.testBit_and, Nat.testBit_shiftRight, testBit_rep (by decide : 32 ≤ 64) (by omega : i < 64) ha, h2 i hi,
      show i < 32 by omega, decide_true, Bool.true_and, Bool.and_true] at this
    rw [← this]; congr 1; omega
  · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, Option.isSome_iff_exists] at this
    rcases this with ⟨v, hv⟩ | ⟨d, hd⟩
    · exact .inl ⟨v, fun a ha => by rw [← sameFlag_spec hv a ha, hf]⟩
    · exact .inr ⟨d, fun a ha => by rw [← sameFlag_spec hd a ha, hf, Nat.testBit_xor]⟩

/-- The levels on the pads, mixed, are the levels on the pads of the mixed chip. -/
theorem pads_mix {E X : Nat} (h : steadyPads (ones n) E X = true) {o : ChipOut} (ho : Wave.mix 23 S X = outBits o)
    {sched : List (Nat × BitVec 20)} {cycle : Nat} (hE : Wave.mix 20 S E = extAt sched cycle) :
    Wave.mix 20 S (stimPads (ones n) E X) = ((Env.stimulus sched).pads cycle o).1 := by
  have hX : ∀ i, i < 23 → parity S (fun a => X.testBit (64 * a + i)) = (outBits o).getLsbD i := fun i hi => by
    rw [← ho, getLsbD_mix]; simp [hi]
  have hE' : ∀ i, i < 20 → parity S (fun a => E.testBit (64 * a + i)) = (extAt sched cycle).getLsbD i := fun i hi => by
    rw [← hE, getLsbD_mix]; simp [hi]
  have b1 : ∀ i, i < 8 → (outBits o).getLsbD i = o.uioOut.getLsbD i := fun i hi => by
    simp only [outBits, BitVec.getLsbD_append]; simp [hi, show i < 7 + 8 by omega]
  have b2 : ∀ i, i < 8 → (outBits o).getLsbD (15 + i) = o.uioOe.getLsbD i := fun i hi => by
    simp only [outBits, BitVec.getLsbD_append]; simp [show ¬ 15 + i < 7 + 8 by omega]
  have b3 : ∀ i, 8 ≤ i → i < 15 → (outBits o).getLsbD i = o.uoOut.getLsbD (i - 8) := fun i h1 h2 => by
    simp only [outBits, BitVec.getLsbD_append]; simp [show i < 7 + 8 by omega, show ¬ i < 8 by omega]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hp : ((Env.stimulus sched).pads cycle o).1.getLsbD i =
      (if i < 8 ∧ o.uioOe.getLsbD i = true then o.uioOut.getLsbD i else if i ≥ 8 ∧ i < 15 then o.uoOut.getLsbD (i - 8)
        else (extAt sched cycle).getLsbD i) := by
    simp only [Env.pads]
    rw [getLsbD_pads _ hi]
    simp [extAt]
  rw [hp, getLsbD_mix]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · rw [parity_congr hS (g := fun a => if X.testBit (64 * a + (15 + i)) then X.testBit (64 * a + i) else E.testBit (64 * a + i)),
      parity_select hS (steadyPads_spec h h8), hX _ (by omega), hX _ (by omega), hE' i hi, b1 i h8, b2 i h8]
    · simp [h8, show ¬ 8 ≤ i by omega]
    · intro a ha
      rw [testBit_stimPads ha E X hi]
      simp only [outAt, getLsbD_field, getLsbD_get]
      simp [h8, hi, show ¬ 8 ≤ i by omega]
  · by_cases h15 : i < 15
    · rw [parity_congr hS (g := fun a => X.testBit (64 * a + i)), hX i (by omega), b3 i (by omega) h15]
      · simp [h8, h15, show 8 ≤ i by omega]
      · intro a ha
        rw [testBit_stimPads ha E X hi]
        simp only [outAt, getLsbD_field]
        simp [h8, h15, show 8 ≤ i by omega, show i - 8 < 7 by omega, show 8 + (i - 8) = i by omega]
    · rw [parity_congr hS (g := fun a => E.testBit (64 * a + i)), hE' i hi]
      · simp [h8, h15]
      · intro a ha
        rw [testBit_stimPads ha E X hi]
        simp [h8, h15, hi]

/-! ## One clock -/

omit hS in
/-- The answer to the question machine `i` asks in this clock, if every lane is steered the same
way. -/
def answerClock (u : Nat) (F : ChipState) (prog : List Instr) (view i : Nat) (c : Chip) : Option (Bool × Word) :=
  if (c.mach i).hostExec || (F.enabled.getLsbD i && decide ((c.mach i).divCount = 0)) then
    answerTick u (F.cfg i) view (fetch prog) (c.mach i)
  else some (false, 0)

/-- If every lane of a machine is steered the same way in a clock, it doesn't matter whether we mix
before the clock or after it. -/
theorem machine_mix (cfg : SMConfig) (en : Bool) (smId view : Nat) (im : BitVec 5 → BitVec 16) (sh : Pins) (s : Mach) {b : Bool} {w : Word}
    (h : (if s.hostExec || (en && decide (s.divCount = 0)) then answerTick (ones n) cfg view (fun p => decode (im p)) s
      else some (false, 0)) = some (b, w)) :
    let r := (Lanes.clock (ones n) cfg en smId view (fun p => decode (im p)) sh s).2 b w
    let q := if (s.mix S).hostExec || (en && decide ((s.mix S).divCount = 0)) then
        SM.tick cfg smId ⟨Wave.mix 32 S view, im⟩ (sh.mix S) (s.mix S) else (s.mix S, sh.mix S)
    (r.1.mix S, r.2.mix S) = ({ q.1 with divCount :=
      if en then (if q.1.divCount = 0 then cfg.div - 1 else q.1.divCount - 1) else q.1.divCount }, q.2) := by
  have e1 : (s.mix S).hostExec = s.hostExec := rfl
  have e2 : (s.mix S).divCount = s.divCount := rfl
  simp only [e1, e2]
  by_cases hc : (s.hostExec || (en && decide (s.divCount = 0))) = true
  · simp only [Lanes.clock, hc, ite_true] at h ⊢
    have ht := tick_mix hS cfg smId view im sh s h
    simp only at ht
    rw [← ht]
    rfl
  · simp only [Lanes.clock, hc] at h ⊢
    cases en with
    | false => rfl
    | true =>
        have hd : ¬ s.divCount = 0 := by
          intro h0; simp [h0] at hc
        simp only [Bool.false_eq_true, ite_false, ite_true, e2, hd]
        rfl

/-- If every lane of machine `i` of the chip is steered the same way in a clock, it doesn't matter
whether we mix before the clock of this machine or after it. -/
theorem clock_mix (F : ChipState) (view : Nat) {i : Nat} (hi : i < 3) (c : Chip) {b : Bool} {w : Word}
    (h : answerClock (ones n) F (program F) view i c = some (b, w)) :
    ((c.clock (ones n) F (program F) view i).2 b w).mix F S = (c.mix F S).stepSM (Wave.mix 32 S view) i := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  by_cases hc : (((⟨m0, m1, m2, sh, s1, s2⟩ : Chip).mach i).hostExec || F.enabled.getLsbD i) = true
  · simp only [Chip.clock, hc, ite_true, answerClock, fetch_program] at h ⊢
    have := machine_mix hS (F.cfg i) (F.enabled.getLsbD i) i view F.imemFn sh _ h
    simp only [Prod.mk.injEq] at this
    simp only [Mach.norm_eq, Pins.norm_eq]
    match i, hi with
    | 0, _ | 1, _ | 2, _ =>
      simp only [Chip.put, Chip.mix, this.1, this.2]
      rfl
  · have hoff : ((((⟨m0, m1, m2, sh, s1, s2⟩ : Chip).mix F S).sm i).hostExec ||
        ((⟨m0, m1, m2, sh, s1, s2⟩ : Chip).mix F S).enabled.getLsbD i) = false := by
      have := Bool.eq_false_iff.mpr hc
      match i, hi with
      | 0, _ | 1, _ | 2, _ => exact this
    rw [stepSM_off _ _ i (by simp [Chip.mix]; omega) hoff]
    simp only [Chip.clock, hc]
    rfl

omit hS in
/-- One clock of machine `i` in every lane, or nothing when the lanes are not all steered the same
way. -/
def _root_.Corollary.Lanes.Chip.tryClock (u : Nat) (F : ChipState) (prog : List Instr) (view i : Nat) (c : Chip) : Option Chip :=
  match answerClock u F prog view i c with
  | none => none
  | some r => some ((c.clock u F prog view i).2 r.1 r.2)

omit hS in
/-- One clock of the chip in every lane with the levels `E` from outside: the outputs in this clock
and the chip after it. -/
def _root_.Corollary.Lanes.Chip.advance (u : Nat) (F : ChipState) (prog : List Instr) (E : Nat) (c : Chip) : Option (Nat × Chip) :=
  force (c.outs u F) fun X =>
  if steadyPads u E X then
    force (c.view u F) fun V =>
    (c.tryClock u F prog V 0).bind fun c => (c.tryClock u F prog V 1).bind fun c => (c.tryClock u F prog V 2).bind fun c =>
    force (stimPads u E X) fun P => some (X, c.shift P)
  else none

/-- If `tryClock` succeeds for machine `i`, it doesn't matter whether we mix before the clock of
this machine or after it. -/
theorem tryClock_mix (F : ChipState) (view : Nat) {i : Nat} (hi : i < 3) {c c' : Chip}
    (h : c.tryClock (ones n) F (program F) view i = some c') : c'.mix F S = (c.mix F S).stepSM (Wave.mix 32 S view) i := by
  unfold Chip.tryClock at h
  split at h
  · exact absurd h (by simp)
  · rename_i r hr
    obtain rfl := Option.some.inj h
    exact clock_mix hS F view hi c hr

/-- **Superposition, one clock of the chip.** If the packed chip does a clock, the chip that is
mixed from its lanes does the same clock: its outputs are the mixed outputs, and the next state is
the mixed next state. -/
theorem advance_mix (F : ChipState) {E X : Nat} {c c' : Chip} (h : c.advance (ones n) F (program F) E = some (X, c'))
    {sched : List (Nat × BitVec 20)} {cycle : Nat} (hE : Wave.mix 20 S E = extAt sched cycle) :
    Wave.mix 23 S X = outBits (c.mix F S).outputs ∧
      ((c.mix F S).step ((Env.stimulus sched).pads cycle (c.mix F S).outputs).1 none).1 = c'.mix F S := by
  simp only [Chip.advance, force_eq] at h
  split at h
  · rename_i hp
    obtain ⟨c0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h
    have ho := outs_mix hS F c
    refine ⟨ho, ?_⟩
    rw [step_eq_clocks _ _ none (by simp), ← pads_mix hS hp ho hE]
    have e0 := tryClock_mix hS F _ (by decide : 0 < 3) h0
    have e1 := tryClock_mix hS F _ (by decide : 1 < 3) h1
    have e2 := tryClock_mix hS F _ (by decide : 2 < 3) h2
    rw [view_mix hS] at e0 e1 e2
    simp only [← e0, ← e1, ← e2]
    rfl
  · exact absurd h (by simp)

end Correct

/-! ## Runs along rows -/

/-- Some clocks with the same levels from outside and the same demands on the outputs, in every
lane. -/
structure Row where
  /-- levels from outside -/
  ext : Nat
  /-- the outputs that matter, by the numbering of `outBits` -/
  mask : BitVec 23
  /-- what they have to be -/
  want : Nat

/-- `m` clocks along the row `r`. `M` is its mask in every lane. -/
def runRow (u : Nat) (F : ChipState) (prog : List Instr) (r : Row) (M : Nat) : Nat → Chip → Option Chip
  | 0, c => some c
  | m + 1, c =>
      match c.advance u F prog r.ext with
      | none => none
      | some x => if (x.1 ^^^ r.want) &&& M = 0 then runRow u F prog r M m x.2 else none

/-! ### Clocks in which no machine executes

With a clock divider most clocks only count (`Chip.Rests`). `skipRow` does them in one step, so that
a run takes as long as the machine has cycles, not as long as the chip has clocks. -/

section Rest

variable {u : Nat} {F : ChipState} {prog : List Instr}

/-- A machine that doesn't execute in a clock only counts down its clock divider. -/
theorem tryClock_rest (V : Nat) {i : Nat} (hi : i < 3) {c : Chip} (h : (c.mach i).hostExec = false)
    (hd : F.enabled.getLsbD i = true → 1 ≤ (c.mach i).divCount) :
    c.tryClock u F prog V i = some (c.put i ((c.mach i).wait (F.enabled.getLsbD i) 1) c.sh) := by
  rw [Chip.tryClock, answerClock, Chip.clock]
  cases e : F.enabled.getLsbD i
  · simp only [h, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false, Mach.wait, Chip.put_mach c hi]
  · have : ¬ (c.mach i).divCount = 0 := by have := hd e; omega
    simp only [h, Bool.or_true, ite_true, Lanes.clock, this, decide_false, Bool.and_false, Bool.or_self, Bool.false_eq_true, ite_false,
      Mach.norm_eq, Pins.norm_eq, Mach.wait]

/-- In a clock in which no machine executes, the chip shows its outputs and just waits. -/
theorem advance_rest {E : Nat} {c : Chip} (h : c.Rests F 1) (hp : steadyPads u E (c.outs u F) = true) :
    c.advance u F prog E = some (c.outs u F, c.wait F (stimPads u E (c.outs u F)) c.sync1 1) := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have t0 := fun V => tryClock_rest (u := u) (prog := prog) V (by decide : 0 < 3) (c := ⟨m0, m1, m2, sh, s1, s2⟩) h0.1 h0.2
  have t1 := fun V => tryClock_rest (u := u) (prog := prog) V (by decide : 1 < 3) (c := ⟨m0.wait (F.enabled.getLsbD 0) 1, m1, m2, sh, s1, s2⟩) h1.1 h1.2
  have t2 := fun V => tryClock_rest (u := u) (prog := prog) V (by decide : 2 < 3)
    (c := ⟨m0.wait (F.enabled.getLsbD 0) 1, m1.wait (F.enabled.getLsbD 1) 1, m2, sh, s1, s2⟩) h2.1 h2.2
  simp only [Chip.advance, force_eq, hp, ite_true, t0, Option.bind_some]
  simp only [Chip.put, Chip.mach, t1, Option.bind_some]
  simp only [Chip.put, Chip.mach, t2, Option.bind_some]
  rfl

/-- The clocks of the row `r` in which no machine executes, in one step. -/
theorem runRow_rest {r : Row} {M : Nat} (m : Nat) : ∀ (k : Nat) {c : Chip}, c.Rests F (k + 1) → steadyPads u r.ext (c.outs u F) = true →
    (c.outs u F ^^^ r.want) &&& M = 0 → runRow u F prog r M (k + 1 + m) c =
      runRow u F prog r M m (c.wait F (stimPads u r.ext (c.outs u F)) (if k = 0 then c.sync1 else stimPads u r.ext (c.outs u F)) (k + 1))
  | 0, c, h, hp, hw => by
      rw [show 0 + 1 + m = m + 1 by omega, runRow, advance_rest h hp]
      simp only [hw, ite_true, Nat.zero_add]
  | k + 1, c, h, hp, hw => by
      have h1 : c.Rests F 1 := fun i hi => ⟨(h i hi).1, fun e => Nat.le_trans (by omega) ((h i hi).2 e)⟩
      rw [show k + 1 + 1 + m = (k + 1 + m) + 1 by omega, runRow, advance_rest h1 hp]
      simp only [hw, ite_true]
      have h' : (c.wait F (stimPads u r.ext (c.outs u F)) c.sync1 1).Rests F (k + 1) := Chip.Rests.wait (by rwa [Nat.add_comm]) _ _
      rw [runRow_rest m k h' (by rwa [Chip.outs_wait]) (by rwa [Chip.outs_wait]), Chip.outs_wait, Chip.wait_wait, Nat.add_comm 1 (k + 1)]
      congr 2
      obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
      split <;> rfl

/-- `runRow`, with one step for all clocks up to the next one in which a machine executes. -/
def skipRow (u : Nat) (F : ChipState) (prog : List Instr) (r : Row) (M : Nat) : Nat → Nat → Chip → Option Chip
  | 0, m, c => runRow u F prog r M m c
  | _ + 1, 0, c => some c
  | fuel + 1, m + 1, c => c.rest F (m + 1) fun k =>
      match k with
      | 0 =>
          match c.advance u F prog r.ext with
          | none => none
          | some x => if (x.1 ^^^ r.want) &&& M = 0 then skipRow u F prog r M fuel m x.2 else none
      | k + 1 => force (c.outs u F) fun X =>
          if steadyPads u r.ext X && decide ((X ^^^ r.want) &&& M = 0) then
            force (stimPads u r.ext X) fun P => skipRow u F prog r M fuel (m - k) (c.wait F P (if k = 0 then c.sync1 else P) (k + 1))
          else none

/-- `skipRow` gives what `runRow` gives. -/
theorem skipRow_eq (r : Row) (M : Nat) : ∀ (fuel m : Nat) (c : Chip), skipRow u F prog r M fuel m c = runRow u F prog r M m c
  | 0, _, _ => by rw [skipRow]
  | _ + 1, 0, _ => by rw [skipRow, runRow]
  | fuel + 1, m + 1, c => by
      obtain ⟨k, hk, h1, h2⟩ := Chip.rest_spec (β := Option Chip) F c (m + 1)
      rw [skipRow, h1]
      cases k with
      | zero =>
          rw [runRow]
          simp only [skipRow_eq r M fuel]
      | succ k =>
          have hr := h2 (by omega)
          simp only [force_eq]
          split
          · rename_i h
            rw [Bool.and_eq_true, decide_eq_true_eq] at h
            rw [skipRow_eq r M fuel, ← runRow_rest (m - k) k hr h.1 h.2, show k + 1 + (m - k) = m + 1 by omega]
          · rename_i h
            rw [Bool.and_eq_true, decide_eq_true_eq] at h
            rw [runRow]
            by_cases hp : steadyPads u r.ext (c.outs u F) = true
            · rw [advance_rest (fun i hi => ⟨(hr i hi).1, fun e => Nat.le_trans (by omega) ((hr i hi).2 e)⟩) hp]
              simp only [ite_eq_right fun hw => h ⟨hp, hw⟩]
            · simp only [Chip.advance, force_eq, ite_eq_right hp]

end Rest

/-- The rows one after the other, each with its number of clocks. -/
def runRows (u : Nat) (F : ChipState) (prog : List Instr) : List (Nat × Row) → Chip → Option Chip
  | [], c => some c
  | (m, r) :: rs, c =>
      force r.ext fun E => force r.want fun W => force (rep u r.mask) fun M =>
      (if m < 8 then runRow u F prog ⟨E, r.mask, W⟩ M m c else skipRow u F prog ⟨E, r.mask, W⟩ M m m c).bind (runRows u F prog rs)

/-- To run a list of rows is to run the first row and then the others. -/
theorem runRows_cons (u : Nat) (F : ChipState) (prog : List Instr) (m : Nat) (r : Row) (rs : List (Nat × Row)) (c : Chip) :
    runRows u F prog ((m, r) :: rs) c = (runRow u F prog r (rep u r.mask) m c).bind (runRows u F prog rs) := by
  simp only [runRows, force_eq, skipRow_eq, ite_self]

/-- The clocks of a list of rows. -/
def total (rows : List (Nat × Row)) : Nat := rows.foldr (fun x t => x.1 + t) 0

/-- `P r j` for every clock `j` of every row `r`, the first clock being `t`. -/
def Along (P : Row → Nat → Prop) : List (Nat × Row) → Nat → Prop
  | [], _ => True
  | (m, r) :: rs, t => (∀ j, t ≤ j → j < t + m → P r j) ∧ Along P rs (t + m)

section Correct

variable {n : Nat} {S : List Nat} (hS : Odd n S)
include hS

/-- A mask in every lane is the mask on the mix. -/
theorem and_rep_mix {w : Nat} (hw : w ≤ 64) (X : Nat) (m : BitVec w) : Wave.mix w S (X &&& rep (ones n) m) = Wave.mix w S X &&& m := by
  refine hS.map (f := fun x => x &&& m) (fun x y z => ?_) fun a ha => by rw [get_and, get_rep hw ha]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases m.getLsbD i <;> simp

/-- The world after `t` clocks of a run without host is the chip `c`, mixed. -/
theorem runRow_sound (F : ChipState) {sched : List (Nat × BitVec 20)} {w : World} {r : Row} : ∀ {m : Nat} {c c' : Chip} {t : Nat},
    runRow (ones n) F (program F) r (rep (ones n) r.mask) m c = some c' → (w.run t).2 = ⟨c.mix F S, .stimulus sched, .idle⟩ →
    (∀ j, t ≤ j → j < t + m → extAt sched j = Wave.mix 20 S r.ext) →
    (w.run (t + m)).2 = ⟨c'.mix F S, .stimulus sched, .idle⟩ ∧
      ∀ j, t ≤ j → j < t + m → (outBits (w.run j).2.st.outputs ^^^ Wave.mix 23 S r.want) &&& r.mask = 0
  | 0, c, c', t, h, hw, _ => by
      obtain rfl := Option.some.inj h
      exact ⟨hw, fun j h1 h2 => by omega⟩
  | m + 1, c, c', t, h, hw, hE => by
      rw [runRow] at h
      split at h
      · exact absurd h (by simp)
      · rename_i x hx
        split at h
        · rename_i hz
          obtain ⟨X, c1⟩ := x
          obtain ⟨h1, h2⟩ := advance_mix hS F hx (hE t (by omega) (by omega)).symm
          have hw1 : (w.run (t + 1)).2 = ⟨c1.mix F S, .stimulus sched, .idle⟩ := by
            rw [World.run, hw]
            show (World.mk _ _ _ : World) = _
            congr 1
          have hz' : (outBits (c.mix F S).outputs ^^^ Wave.mix 23 S r.want) &&& r.mask = 0 := by
            rw [← h1, ← mix_xor, ← and_rep_mix hS (by decide)]
            exact (congrArg (Wave.mix 23 S) hz).trans (mix_zero 23 S)
          obtain ⟨a1, a2⟩ := runRow_sound F h hw1 fun j h1 h2 => hE j (by omega) (by omega)
          rw [show t + (m + 1) = t + 1 + m by omega]
          refine ⟨a1, fun j h1 h2 => ?_⟩
          by_cases hj : j = t
          · subst hj; rw [hw]; exact hz'
          · exact a2 j (by omega) (by omega)
        · exact absurd h (by simp)

/-- **Superposition of whole runs.** If the packed run along the rows succeeds, then for every odd
set of lanes the run of the chip model that starts in the mix of the chips and gets the mix of the
levels shows the mix of what the rows demand on every clock, and ends in the mix of the chips at the
end. -/
theorem runRows_sound (F : ChipState) {sched : List (Nat × BitVec 20)} {w : World} : ∀ {rows : List (Nat × Row)} {c c' : Chip} {t : Nat},
    runRows (ones n) F (program F) rows c = some c' → (w.run t).2 = ⟨c.mix F S, .stimulus sched, .idle⟩ →
    Along (fun r j => extAt sched j = Wave.mix 20 S r.ext) rows t →
    (w.run (t + total rows)).2 = ⟨c'.mix F S, .stimulus sched, .idle⟩ ∧
      Along (fun r j => (outBits (w.run j).2.st.outputs ^^^ Wave.mix 23 S r.want) &&& r.mask = 0) rows t
  | [], c, c', t, h, hw, _ => by
      obtain rfl := Option.some.inj h
      exact ⟨hw, trivial⟩
  | (m, r) :: rs, c, c', t, h, hw, hE => by
      rw [runRows_cons] at h
      obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a1, a2⟩ := runRow_sound hS F h1 hw hE.1
      obtain ⟨b1, b2⟩ := runRows_sound F h2 a1 hE.2
      rw [show t + total ((m, r) :: rs) = t + m + total rs by simp only [total, List.foldr_cons]; omega]
      exact ⟨b1, a2, b2⟩

end Correct

/-! ## Rows that may last longer -/

deriving instance DecidableEq for Mach, Pins, Chip

/-- The states that more clocks of the row `r` lead to from `c`, on top of `seen`, until one is in
`seen`. It's `none` if a clock fails, or after `fuel` clocks. -/
def orbit (u : Nat) (F : ChipState) (prog : List Instr) (r : Row) : Nat → List Chip → Chip → Option (List Chip)
  | 0, _, _ => none
  | fuel + 1, seen, c =>
      if c ∈ seen then some seen else (runRows u F prog [(1, r)] c).bind fun c' => orbit u F prog r fuel (c :: seen) c'

/-- The states that any number of clocks of the row `r` leads to from the states `cs`. -/
def orbits (u : Nat) (F : ChipState) (prog : List Instr) (r : Row) : List Chip → Option (List Chip)
  | [] => some []
  | c :: cs => (orbits u F prog r cs).bind fun l => orbit u F prog r 4096 l c

/-- The results of `f` on `cs`, each once. It's `none` if `f` fails on one of them. -/
def each (f : Chip → Option Chip) : List Chip → Option (List Chip)
  | [] => some []
  | c :: cs => (f c).bind fun c' => (each f cs).bind fun l => some (if c' ∈ l then l else c' :: l)

/-- The states in which the rows end, from any state in `cs`, when a marked row lasts any number of
clocks longer. -/
def runMarked (u : Nat) (F : ChipState) (prog : List Instr) : List (Nat × Bool × Row) → List Chip → Option (List Chip)
  | [], cs => some cs
  | (m, b, r) :: rs, cs =>
      (each (runRows u F prog [(m, r)]) cs).bind fun cs' =>
        (if b then orbits u F prog r cs' else some cs').bind fun cs'' => runMarked u F prog rs cs''

/-- `rows` are the marked rows `l`, where each marked row lasts as long as it likes. -/
inductive Stretch : List (Nat × Bool × Row) → List (Nat × Row) → Prop
  | nil : Stretch [] []
  | same {m b r l rows} : Stretch l rows → Stretch ((m, b, r) :: l) ((m, r) :: rows)
  | more {m r l rows} (g : Nat) : Stretch l rows → Stretch ((m, true, r) :: l) ((m + g, r) :: rows)

/-- Rows that last just as long as they say can go in front. -/
theorem Stretch.map {b : Bool} {l : List (Nat × Bool × Row)} {rows : List (Nat × Row)} (h : Stretch l rows) :
    ∀ a : List (Nat × Row), Stretch ((a.map fun x => (x.1, b, x.2)) ++ l) (a ++ rows)
  | [] => h
  | _ :: a => .same (h.map a)

/-- `m + g` clocks of a row are `m` clocks and then `g`. -/
theorem runRow_add (u : Nat) (F : ChipState) (prog : List Instr) (r : Row) (M g : Nat) : ∀ (m : Nat) (c : Chip),
    runRow u F prog r M (m + g) c = (runRow u F prog r M m c).bind (runRow u F prog r M g)
  | 0, c => by rw [Nat.zero_add]; rfl
  | m + 1, c => by
      rw [show m + 1 + g = m + g + 1 by omega, runRow, runRow]
      split
      · rfl
      · split
        · exact runRow_add u F prog r M g m _
        · rfl

/-- The first row as a run of its own, and then the others. -/
theorem runRows_one (u : Nat) (F : ChipState) (prog : List Instr) (m : Nat) (r : Row) (rs : List (Nat × Row)) (c : Chip) :
    runRows u F prog ((m, r) :: rs) c = (runRows u F prog [(m, r)] c).bind (runRows u F prog rs) := by
  rw [runRows_cons, runRows_cons]
  cases runRow u F prog r (rep u r.mask) m c <;> rfl

section Orbit

variable {u : Nat} {F : ChipState} {prog : List Instr} {r : Row}

/-- One more clock of the row `r` leads from a state of the list to a state of the list. -/
def Closed (u : Nat) (F : ChipState) (prog : List Instr) (r : Row) (cs : List Chip) : Prop :=
  ∀ c ∈ cs, ∃ c' ∈ cs, runRows u F prog [(1, r)] c = some c'

/-- If `orbit` succeeds, `c` and all of `seen` are in the result, and one more clock doesn't lead
out of it. -/
theorem orbit_closed : ∀ {fuel : Nat} {seen cs : List Chip} {c : Chip}, orbit u F prog r fuel seen c = some cs →
    (∀ x ∈ seen, ∃ y, (y ∈ seen ∨ y = c) ∧ runRows u F prog [(1, r)] x = some y) → c ∈ cs ∧ (∀ x ∈ seen, x ∈ cs) ∧ Closed u F prog r cs
  | 0, _, _, _, h, _ => by simp [orbit] at h
  | fuel + 1, seen, cs, c, h, hs => by
      rw [orbit] at h
      split at h
      · rename_i hc
        obtain rfl := Option.some.inj h
        refine ⟨hc, fun _ hx => hx, fun x hx => ?_⟩
        obtain ⟨y, hy, h1⟩ := hs x hx
        exact ⟨y, hy.elim id fun hy => hy ▸ hc, h1⟩
      · obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨-, a2, a3⟩ := orbit_closed h2 fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨c1, .inr rfl, h1⟩
          · obtain ⟨y, hy, h3⟩ := hs x hx
            exact ⟨y, .inl (hy.elim (List.mem_cons_of_mem _) fun hy => hy ▸ List.mem_cons_self), h3⟩
        exact ⟨a2 c List.mem_cons_self, fun x hx => a2 x (List.mem_cons_of_mem _ hx), a3⟩

/-- If `orbits` succeeds, all of `cs` are in the result, and one more clock doesn't lead out of
it. -/
theorem orbits_closed : ∀ {cs cs' : List Chip}, orbits u F prog r cs = some cs' → (∀ c ∈ cs, c ∈ cs') ∧ Closed u F prog r cs'
  | [], _, h => by obtain rfl := Option.some.inj h; exact ⟨fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | c :: cs, cs', h => by
      obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a1, a2⟩ := orbits_closed h1
      obtain ⟨b1, b2, b3⟩ := orbit_closed h2 fun x hx => (a2 x hx).imp fun y hy => ⟨.inl hy.1, hy.2⟩
      exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ b1) fun hx => b2 x (a1 x hx), b3⟩

/-- If `each` succeeds, the result for each state of the list is in it. -/
theorem each_spec {f : Chip → Option Chip} : ∀ {cs cs' : List Chip}, each f cs = some cs' → ∀ c ∈ cs, ∃ c' ∈ cs', f c = some c'
  | [], _, _, _, h => absurd h List.not_mem_nil
  | c :: cs, cs', h, x, hx => by
      obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
      have h4 := Option.some.inj h4
      have sub : ∀ y, y = c1 ∨ y ∈ l → y ∈ cs' := fun y hy => by
        rw [← h4]
        split
        · rename_i hc; exact hy.elim (fun h => h ▸ hc) id
        · exact List.mem_cons.mpr hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨c1, sub _ (.inl rfl), h1⟩
      · obtain ⟨y, hy, h5⟩ := each_spec h3 x hx
        exact ⟨y, sub y (.inr hy), h5⟩

/-- A run along a list with one row is a run along this row. -/
theorem runRows_single (m : Nat) (c : Chip) : runRows u F prog [(m, r)] c = runRow u F prog r (rep u r.mask) m c := by
  rw [runRows_cons]
  cases runRow u F prog r (rep u r.mask) m c <;> rfl

/-- If one more clock doesn't lead out of a list of states, no number of clocks does. -/
theorem Closed.run {cs : List Chip} (h : Closed u F prog r cs) : ∀ (g : Nat) {c : Chip}, c ∈ cs →
    ∃ c' ∈ cs, runRow u F prog r (rep u r.mask) g c = some c'
  | 0, c, hc => ⟨c, hc, rfl⟩
  | g + 1, c, hc => by
      obtain ⟨c1, h1, h2⟩ := h c hc
      obtain ⟨c2, h3, h4⟩ := h.run g h1
      rw [runRows_single] at h2
      exact ⟨c2, h3, by rw [Nat.add_comm, runRow_add, h2]; exact h4⟩

end Orbit

/-- **Breaks.** The rows end in one of the states that `runMarked` found, however long the marked
rows last. -/
theorem runMarked_stretch {u : Nat} {F : ChipState} {prog : List Instr} {l : List (Nat × Bool × Row)} {rows : List (Nat × Row)}
    (hs : Stretch l rows) : ∀ {cs cs' : List Chip}, runMarked u F prog l cs = some cs' →
      ∀ c ∈ cs, ∃ c' ∈ cs', runRows u F prog rows c = some c' := by
  -- the first row, and then the states in which it may end
  have step : ∀ {m : Nat} {b : Bool} {r : Row} {l : List (Nat × Bool × Row)} {cs cs' : List Chip},
      runMarked u F prog ((m, b, r) :: l) cs = some cs' → ∃ cs1, runMarked u F prog l cs1 = some cs' ∧ (b = true → Closed u F prog r cs1) ∧
        ∀ c ∈ cs, ∃ c1 ∈ cs1, runRow u F prog r (rep u r.mask) m c = some c1 := by
    intro m b r l cs cs' h
    rw [runMarked] at h
    obtain ⟨cs0, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs1, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    refine ⟨cs1, h4, fun hb => ?_, fun c hc => ?_⟩
    · rw [hb, ite_eq_left rfl] at h3; exact (orbits_closed h3).2
    · obtain ⟨c1, h5, h6⟩ := each_spec h1 c hc
      rw [runRows_single] at h6
      refine ⟨c1, ?_, h6⟩
      cases b
      · rw [ite_eq_right (by decide)] at h3; exact Option.some.inj h3 ▸ h5
      · rw [ite_eq_left rfl] at h3; exact (orbits_closed h3).1 c1 h5
  induction hs with
  | nil => intro cs cs' h c hc; exact ⟨c, Option.some.inj h ▸ hc, rfl⟩
  | same _ ih =>
      intro cs cs' h c hc
      obtain ⟨cs1, h1, -, h3⟩ := step h
      obtain ⟨c1, h4, h5⟩ := h3 c hc
      obtain ⟨c2, h6, h7⟩ := ih h1 c1 h4
      exact ⟨c2, h6, by rw [runRows_one, runRows_single, h5]; exact h7⟩
  | more g _ ih =>
      intro cs cs' h c hc
      obtain ⟨cs1, h1, h2, h3⟩ := step h
      obtain ⟨c1, h4, h5⟩ := h3 c hc
      obtain ⟨c2, h6, h7⟩ := (h2 rfl).run g h4
      obtain ⟨c3, h8, h9⟩ := ih h1 c2 h6
      exact ⟨c3, h8, by rw [runRows_one, runRows_single, runRow_add, h5, Option.bind_some, h7]; exact h9⟩

/-! ## Rows that demand the same

Within a row the run skips the clocks in which a machine only counts. In a drawing with one clock
per cell every clock is a row, so neighbours that demand the same are joined first. -/

/-- The two rows demand the same. -/
def Row.same (a b : Row) : Bool := decide (a.ext = b.ext) && decide (a.mask = b.mask) && decide (a.want = b.want)

/-- Two rows that demand the same are equal. -/
theorem Row.eq_of_same {a b : Row} (h : a.same b = true) : a = b := by
  obtain ⟨e, m, w⟩ := a
  obtain ⟨e', m', w'⟩ := b
  simp only [Row.same, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rfl

/-- The row `(m, b, r)` and then `l`, with neighbours joined if they demand the same and neither is
a break. -/
def joinFrom : List (Nat × Bool × Row) → Nat → Bool → Row → List (Nat × Bool × Row)
  | [], m, b, r => [(m, b, r)]
  | (m', b', r') :: l, m, b, r =>
      if !b && !b' && r.same r' then force (m + m') fun n => joinFrom l n false r else (m, b, r) :: joinFrom l m' b' r'

/-- Marked rows with neighbours joined. -/
def join : List (Nat × Bool × Row) → List (Nat × Bool × Row)
  | [] => []
  | (m, b, r) :: l => joinFrom l m b r

/-- Joined rows lead to the same state, however long the breaks last. -/
theorem stretch_joinFrom (u : Nat) (F : ChipState) (prog : List Instr) : ∀ (l : List (Nat × Bool × Row)) (m : Nat) (b : Bool) (r : Row)
    {rows : List (Nat × Row)}, Stretch ((m, b, r) :: l) rows →
      ∃ rows', Stretch (joinFrom l m b r) rows' ∧ runRows u F prog rows' = runRows u F prog rows
  | [], _, _, _, rows, h => ⟨rows, h, rfl⟩
  | (m', b', r') :: l, m, b, r, rows, h => by
      rw [joinFrom]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨rfl, rfl⟩, hr⟩ := hc
        obtain rfl := Row.eq_of_same hr
        cases h with
        | same h => cases h with
          | same h =>
              rw [force_eq]
              obtain ⟨rows', h1, h2⟩ := stretch_joinFrom u F prog l (m + m') false r (.same h)
              refine ⟨rows', h1, h2.trans (funext fun c => ?_)⟩
              rw [runRows_cons, runRows_cons, runRow_add]
              cases runRow u F prog r (rep u r.mask) m c with
              | none => rfl
              | some c1 => rw [Option.bind_some, Option.bind_some, runRows_cons]
      · cases h with
        | same h =>
            obtain ⟨rows', h1, h2⟩ := stretch_joinFrom u F prog l m' b' r' h
            exact ⟨_, .same h1, funext fun c => by rw [runRows_cons, runRows_cons, h2]⟩
        | more g h =>
            obtain ⟨rows', h1, h2⟩ := stretch_joinFrom u F prog l m' b' r' h
            exact ⟨_, .more g h1, funext fun c => by rw [runRows_cons, runRows_cons, h2]⟩

/-- **Breaks, after rows were joined.** If `runMarked` gets through the joined rows, the rows
themselves end in one of the states that it found, however long the marked ones last. -/
theorem runMarked_join {u : Nat} {F : ChipState} {prog : List Instr} {rows : List (Nat × Row)} : ∀ {l : List (Nat × Bool × Row)}, Stretch l rows →
    ∀ {cs cs' : List Chip}, runMarked u F prog (join l) cs = some cs' → ∀ c ∈ cs, ∃ c' ∈ cs', runRows u F prog rows c = some c'
  | [], hs, _, _, h => runMarked_stretch hs h
  | (m, b, r) :: l, hs, _, _, h => by
      obtain ⟨rows', h1, h2⟩ := stretch_joinFrom u F prog l m b r hs
      rw [← h2]
      exact runMarked_stretch h1 h

/-- If no row is marked, `runMarked` from a single state finds the state in which the rows end. -/
theorem runMarked_plain {u : Nat} {F : ChipState} {prog : List Instr} {rows : List (Nat × Row)} {c : Chip} {cs : List Chip}
    (h : runMarked u F prog (join (rows.map fun x => (x.1, false, x.2))) [c] = some cs) : ∃ c' ∈ cs, runRows u F prog rows c = some c' := by
  have hs := Stretch.nil.map (b := false) rows
  rw [List.append_nil, List.append_nil] at hs
  exact runMarked_join hs h c (List.mem_singleton.mpr rfl)

end Wave
