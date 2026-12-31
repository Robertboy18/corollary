import Pio.Inputs

/-!
# Running without autopush or autopull

`every_manual` is `every` without its conditions on the run. The program may be any 32 words that
the datasheet gives a meaning (`defined`), except those that run data as an instruction. For such a
program the datasheet says what happens on every clock, and Corollary does the same on every clock.
With more than one machine on, no instruction may wait for an IRQ flag or clear one.

The machines of both get the same levels of the pins, those that the chip has for its own. How the
levels reach the machines of an RP2040 is in `Pio/Inputs.lean`, and `Pio/Verilog.lean` compares the
two with that.
-/

namespace Pio

open Corollary (ChipState)

/-! ## Words -/

/-- The tables of 3.4 give `w` a meaning (`execute_isSome`). -/
def defined (w : BitVec 16) : Bool :=
  match (w.extractLsb' 13 3).toNat with
  | 1 => w.extractLsb' 5 2 != 3#2
  | 2 => w.extractLsb' 5 3 != 4#3 && w.extractLsb' 5 3 != 5#3
  | 4 => w.extractLsb' 0 5 == 0#5
  | 5 => w.extractLsb' 5 3 != 3#3 && w.extractLsb' 3 2 != 3#2 && w.extractLsb' 0 3 != 4#3
  | 6 => !w.getLsbD 7
  | 7 => w.extractLsb' 5 3 == 0#3 || w.extractLsb' 5 3 == 1#3 || w.extractLsb' 5 3 == 2#3 || w.extractLsb' 5 3 == 4#3
  | _ => true

/-- `OUT EXEC` and `MOV EXEC`, which run data as the next instruction. -/
def runsData (w : BitVec 16) : Bool :=
  w.extractLsb' 13 3 == 3#3 && w.extractLsb' 5 3 == 7#3 || w.extractLsb' 13 3 == 5#3 && w.extractLsb' 5 3 == 4#3

/-- `WAIT IRQ`, `IRQ CLEAR` and `IRQ WAIT`, which look at a flag or clear one. -/
def usesFlags (w : BitVec 16) : Bool :=
  w.extractLsb' 13 3 == 1#3 && w.extractLsb' 5 2 == 2#2 || w.extractLsb' 13 3 == 6#3 && (w.getLsbD 6 || w.getLsbD 5)

/-- The state after an outcome. -/
def Outcome.state : Outcome → State
  | .next s _ | .jump _ s _ | .exec _ s _ | .stall s _ => s

/-- What an outcome does to pins and flags. -/
def Outcome.effect : Outcome → Effect
  | .next _ e | .jump _ _ e | .exec _ _ e | .stall _ e => e

/-- The outcome runs data as the next instruction. -/
def Outcome.isExec : Outcome → Bool
  | .exec .. => true
  | _ => false

section

variable (c : Config) (id : Nat) (i : Inputs) (s : State)

/-- Every operation of a `MOV` has a meaning but number 3, which is reserved. -/
theorem movOperation_isSome (v : BitVec 32) (p : BitVec 2) : (movOperation v p.toNat).isSome = (p != 3#2) := by
  rcases cases2 p with rfl | rfl | rfl | rfl <;> rfl

/-- Every destination of a `MOV` has a meaning but number 3, which is reserved. -/
theorem movTo_isSome (v : BitVec 32) (f : BitVec 3) : (movTo c s v f.toNat).isSome = (f != 3#3) := by
  rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every source of a `MOV` has a meaning but number 4, which is reserved. -/
theorem movSource_isSome (q : BitVec 3) : (movSource c i s q.toNat).isSome = (q != 4#3) := by
  rcases cases3 q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A `MOV` has a meaning if its destination, its operation and its source have one. -/
theorem mov_isSome (f : BitVec 3) (p : BitVec 2) (q : BitVec 3) :
    (mov c i s f.toNat p.toNat q.toNat).isSome = (f != 3#3 && p != 3#2 && q != 4#3) := by
  have h1 := movSource_isSome c i s q
  unfold mov
  cases h : movSource c i s q.toNat with
  | none =>
      rw [h] at h1
      rw [← h1]; simp
  | some v =>
      rw [h] at h1
      have h2 := movOperation_isSome v p
      rw [← h1, Option.bind_some]
      cases h' : movOperation v p.toNat with
      | none =>
          rw [h'] at h2
          rw [← h2]; simp
      | some v' =>
          rw [h'] at h2
          rw [← h2, Option.bind_some, movTo_isSome]; simp

/-- `defined` are the words for which `execute` has an outcome, in every state. -/
theorem execute_isSome (w : BitVec 16) : (execute c id i s w).isSome = defined w := by
  unfold execute defined
  generalize w.extractLsb' 13 3 = op
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.reduceToNat]
  · rfl
  · generalize w.extractLsb' 5 2 = q
    rcases cases2 q with rfl | rfl | rfl | rfl <;> rfl
  · generalize w.extractLsb' 5 3 = f
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · by_cases h : w.extractLsb' 0 5 = 0#5
    · rw [h, ite_eq_right (by simp)]
      split <;> rfl
    · rw [ite_eq_left (show w.extractLsb' 0 5 ≠ 0 from h), beq_eq_false_iff_ne.mpr h]; rfl
  · exact mov_isSome c i s _ _ _
  · cases w.getLsbD 7 <;> rfl
  · generalize w.extractLsb' 5 3 = f
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

variable {c id i s}

/-- What an attempt leaves alone: the latch, unless the instruction runs data, and the flags, unless
it is one that clears them. -/
theorem execute_keeps {w : BitVec 16} {o : Outcome} (h : execute c id i s w = some o) :
    o.state.latch = s.latch ∧ o.state.forced = s.forced ∧ (runsData w = false → o.isExec = false) ∧ (usesFlags w = false → o.effect.irqClear = 0) := by
  unfold execute at h
  unfold runsData usesFlags
  generalize w.extractLsb' 13 3 = op at h ⊢
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] at h
  · -- JMP
    have go : ∀ (p : Bool) (g : BitVec 5) (t : State), t.latch = s.latch → t.forced = s.forced →
        ∀ o, o = (if p then Outcome.jump g t {} else .next t {}) →
        o.state.latch = s.latch ∧ o.state.forced = s.forced ∧ o.isExec = false ∧ o.effect.irqClear = 0 := by
      intro p g t h1 h2 o ho; subst ho; cases p <;> exact ⟨h1, h2, rfl, rfl⟩
    rw [Option.some.injEq] at h
    have key : o.state.latch = s.latch ∧ o.state.forced = s.forced ∧ o.isExec = false ∧ o.effect.irqClear = 0 := by
      generalize w.extractLsb' 0 5 = g at h
      generalize w.extractLsb' 5 3 = f at h
      rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine go _ g _ ?_ ?_ o h.symm <;> rfl
    exact ⟨key.1, key.2.1, fun _ => key.2.2.1, fun _ => key.2.2.2⟩
  · -- WAIT
    generalize w.extractLsb' 0 5 = g at h
    generalize w.extractLsb' 5 2 = q at h ⊢
    rcases cases2 q with rfl | rfl | rfl | rfl <;> simp only [wait, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at h <;> subst h
    · split <;> exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    · split <;> exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    · split <;> exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
  · -- IN
    obtain ⟨v, -, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    unfold shiftIn
    dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · -- OUT
    rw [Option.some.injEq] at h
    subst h
    generalize w.extractLsb' 0 5 = g
    generalize w.extractLsb' 5 3 = f
    unfold out
    dsimp only
    split
    · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    · rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
          | exact ⟨rfl, rfl, fun h => absurd h (by decide), fun _ => rfl⟩
  · -- PUSH and PULL
    split at h
    · exact absurd h (by simp)
    · split at h <;> rw [Option.some.injEq] at h <;> subst h
      · unfold pull
        split
        · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
        · split
          · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
          · split <;> exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
      · unfold push
        repeat' split
        all_goals exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · -- MOV
    obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
    generalize w.extractLsb' 5 3 = f at h ⊢
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [movTo, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
        first
          | exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
          | exact ⟨rfl, rfl, fun h => absurd h (by decide), fun _ => rfl⟩
  · -- IRQ
    split at h
    · exact absurd h (by simp)
    · rw [Option.some.injEq] at h
      subst h
      unfold irq
      split
      · rename_i h6
        exact ⟨rfl, rfl, fun _ => rfl, fun h => by rw [h6] at h; exact absurd h (by simp)⟩
      · repeat' split
        all_goals exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · -- SET
    generalize w.extractLsb' 5 3 = f at h
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [set, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end

/-! ## Directions -/

/-- The GPIOs whose directions `SET PINDIRS` or `OUT PINDIRS` sets, as a mask. -/
def turnedAlone (c : Config) (w : BitVec 16) : BitVec 32 :=
  match (w.extractLsb' 13 3).toNat with
  | 3 => if w.extractLsb' 5 3 = 4#3 then pins c.outBase c.outCount.toNat else 0
  | 7 => if w.extractLsb' 5 3 = 4#3 then pins c.setBase c.setCount.toNat else 0
  | _ => 0

/-- The GPIOs whose directions `w` can set, by itself or by its side-set. -/
def turnedBy (c : Config) (w : BitVec 16) : BitVec 32 :=
  turnedAlone c w ||| match sideOf c w with
    | some (_, n) => if c.sidePindir then pins c.sidesetBase n else 0
    | none => 0

section

variable {c : Config} {id : Nat} {i : Inputs} {s : State}

/-- An attempt at `w` sets the directions of the GPIOs in `turnedAlone c w`, or none. -/
theorem execute_turns {w : BitVec 16} {o : Outcome} (h : execute c id i s w = some o) : o.effect.dirMask = 0 ∨ o.effect.dirMask = turnedAlone c w := by
  unfold execute at h
  unfold turnedAlone
  generalize w.extractLsb' 13 3 = op at h ⊢
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] at h ⊢
  · -- JMP
    have go : ∀ (p : Bool) (g : BitVec 5) (t : State) (o : Outcome), o = (if p then Outcome.jump g t {} else .next t {}) → o.effect.dirMask = 0 := by
      intro p g t o ho; subst ho; cases p <;> rfl
    rw [Option.some.injEq] at h
    generalize w.extractLsb' 0 5 = g at h
    generalize w.extractLsb' 5 3 = f at h
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inl (go _ g _ o h.symm)
  · -- WAIT
    generalize w.extractLsb' 0 5 = g at h
    generalize w.extractLsb' 5 2 = q at h
    rcases cases2 q with rfl | rfl | rfl | rfl <;> simp only [wait, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at h <;> subst h
    · split <;> exact .inl rfl
    · split <;> exact .inl rfl
    · split
      · split <;> exact .inl rfl
      · exact .inl rfl
  · -- IN
    obtain ⟨v, -, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    unfold shiftIn
    dsimp only
    repeat' split
    all_goals exact .inl rfl
  · -- OUT
    rw [Option.some.injEq] at h
    subst h
    generalize w.extractLsb' 0 5 = g
    generalize w.extractLsb' 5 3 = f
    unfold out
    dsimp only
    split
    · exact .inl rfl
    · rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr rfl
  · -- PUSH and PULL
    split at h
    · exact absurd h (by simp)
    · split at h <;> rw [Option.some.injEq] at h <;> subst h
      · unfold pull
        split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · split <;> exact .inl rfl
      · unfold push
        repeat' split
        all_goals exact .inl rfl
  · -- MOV
    obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
    generalize w.extractLsb' 5 3 = f at h
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [movTo, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact .inl rfl
  · -- IRQ
    split at h
    · exact absurd h (by simp)
    · rw [Option.some.injEq] at h
      subst h
      unfold irq
      repeat' split
      all_goals exact .inl rfl
  · -- SET
    generalize w.extractLsb' 5 3 = f at h ⊢
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [set, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> first | exact .inl rfl | exact .inr rfl

/-- With its side-set `w` sets only the directions of `turnedBy`, so none under a mask `M` that has
none of those. -/
theorem withSide_turns (w : BitVec 16) {e : Effect} (h : e.dirMask = 0 ∨ e.dirMask = turnedAlone c w) {M : BitVec 32} (hm : turnedBy c w &&& M = 0) :
    (withSide c w e).dirMask &&& M = 0 := by
  unfold turnedBy at hm
  obtain ⟨h1, h2⟩ := or_and_zero hm
  have h3 : e.dirMask &&& M = 0 := by
    rcases h with h | h
    · rw [h]; exact BitVec.zero_and
    · rw [h]; exact h1
  unfold withSide
  cases hs : sideOf c w with
  | none => exact h3
  | some x =>
      rw [hs] at h2
      dsimp only at h2 ⊢
      by_cases hp : c.sidePindir = true
      · rw [ite_eq_left hp] at h2 ⊢
        show (e.dirMask ||| pins c.sidesetBase x.2) &&& M = 0
        rw [BitVec.and_or_distrib_right, h3, h2]; decide
      · rw [ite_eq_right hp]; exact h3

/-- A machine with nothing in its latch sets no directions but those that the words of the program
set. -/
theorem clock_turns {mem : BitVec 5 → BitVec 16} {on : Bool} {m m' : Machine} {e : Effect} (h : m.clock c id mem on i = some (m', e))
    (hl : m.s.latch = none) {M : BitVec 32} (hm : ∀ a, turnedBy c (mem a) &&& M = 0) : e.dirMask &&& M = 0 := by
  unfold Machine.clock at h
  split at h
  · obtain ⟨⟨t, e'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    obtain rfl : e' = e := congrArg Prod.snd h2
    unfold cycle at h1
    split at h1
    · obtain rfl : ({} : Effect) = e' := congrArg Prod.snd (Option.some.inj h1)
      exact BitVec.zero_and
    · obtain ⟨o, h3, h4⟩ := Option.map_eq_some_iff.mp h1
      have h5 := withSide_turns _ (execute_turns h3) (show turnedBy c (m.s.word mem) &&& M = 0 by unfold State.word; rw [hl]; exact hm _)
      obtain rfl : (finish c m.s (m.s.word mem) o).2 = e' := congrArg Prod.snd h4
      cases o <;> exact h5
  · obtain rfl : ({} : Effect) = e := congrArg Prod.snd (Option.some.inj h)
    exact BitVec.zero_and

end

/-- A write under the mask `m` leaves the bits of `M` alone if the two have nothing in common. -/
theorem put_off {m d r M : BitVec 32} (h : m &&& M = 0) : Pio.put m d r &&& M = r &&& M := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (·.getLsbD i) h
  simp only [Pio.put, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] at this ⊢
  revert this
  cases m.getLsbD i <;> cases d.getLsbD i <;> cases r.getLsbD i <;> cases M.getLsbD i <;> decide

/-- The directions of the pins that no word of the program sets stay what they are. -/
theorem Block.clock_turns {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} {gpio : BitVec 32} {bus : Option Bus} {b b' : Block}
    (h : b.clock c mem on gpio bus = some b') (hl : ∀ m, (b.get m).s.latch = none) {M : BitVec 32} (hm : ∀ m a, turnedBy (c m) (mem a) &&& M = 0) :
    b'.dir &&& M = b.dir &&& M := by
  obtain ⟨b1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have hs : (b.served bus).dir = b.dir ∧ ∀ m, ((b.served bus).get m).s.latch = none := by
    cases bus with
    | none => exact ⟨rfl, hl⟩
    | some a => cases a with
      | pop k =>
          refine ⟨by match k with | 0 | 1 | 2 => rfl, fun m => ?_⟩
          show ((b.put k _).get m).s.latch = none
          rw [get_put]
          split
          · exact hl k
          · exact hl m
      | _ => exact ⟨rfl, hl⟩
  have h3 : b1.dir &&& M = b.dir &&& M := by
    unfold Block.machines at h1
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists] at h1
    obtain ⟨m0, e0, q0, m1, e1, q1, m2, e2, q2, rfl⟩ := h1
    show Pio.put e2.dirMask e2.dirData (Pio.put e1.dirMask e1.dirData (Pio.put e0.dirMask e0.dirData (b.served bus).dir)) &&& M = _
    rw [put_off (Pio.clock_turns q2 (hs.2 2) (hm 2)), put_off (Pio.clock_turns q1 (hs.2 1) (hm 1)), put_off (Pio.clock_turns q0 (hs.2 0) (hm 0)), hs.1]
  rw [← h3]
  cases bus with
  | none => rw [Option.some.inj h2]
  | some a =>
      cases a with
      | pop m => rw [Option.some.inj h2]
      | clearIrq x => rw [← Option.some.inj h2]
      | forceIrq x => rw [← Option.some.inj h2]
      | push m w =>
          rw [← Option.some.inj h2]
          dsimp only
          split
          · match m with | 0 | 1 | 2 => rfl
          · rfl
      | force m w =>
          have h2 : (if (b1.get m).s.delay = 0 ∧ (b1.get m).s.latch = none ∧ ¬ (b1.get m).s.irqWaiting = true ∧ ¬ (b1.get m).s.pushWaiting = true then
            some (b1.put m { b1.get m with s := { (b1.get m).s with latch := some w, forced := true } }) else none) = some b' := h2
          split at h2
          · rw [← Option.some.inj h2]
            match m with | 0 | 1 | 2 => rfl
          · exact absurd h2 (by simp)

/-! ## One machine -/

/-- Nothing waits in the instruction latch. -/
def State.Fetches (s : State) : Prop := s.latch = none ∧ s.forced = false

/-- A refill of the OSR puts nothing into the latch. -/
theorem refill_fetches {c : Config} {t : State} (h : t.Fetches) : (refill c t).Fetches := by
  obtain ⟨x, y, z, h1⟩ := refill_with (c := c) t
  rw [h1]; exact h

/-- A side-set clears no flag. -/
theorem withSide_clear (c : Config) (w : BitVec 16) (e : Effect) : (withSide c w e).irqClear = e.irqClear := by
  unfold withSide
  split
  · rfl
  · dsimp only; split <;> rfl

/-- A program whose words have a meaning and do not run data: every clock is defined, and the latch
stays empty. -/
theorem clock_fetches {c : Config} {id : Nat} {mem : BitVec 5 → BitVec 16} {on : Bool} {i : Inputs} {m : Machine}
    (hd : ∀ a, defined (mem a) = true) (hr : ∀ a, runsData (mem a) = false) (h : m.s.Fetches) :
    ∃ m' e, m.clock c id mem on i = some (m', e) ∧ m'.s.Fetches ∧ (on = false → e = {}) ∧ ((∀ a, usesFlags (mem a) = false) → e.irqClear = 0) := by
  have hf : ¬ m.s.forced = true := by rw [h.2]; exact Bool.false_ne_true
  have hw : m.s.word mem = mem m.s.pc := by unfold State.word; rw [h.1]; rfl
  unfold Machine.clock
  by_cases h1 : m.s.forced = true ∨ on = true ∧ m.count ≤ 1
  · rw [ite_eq_left h1]
    have hon : on = true := (h1.resolve_left hf).1
    unfold cycle
    by_cases h2 : m.s.Idle
    · rw [ite_eq_left h2]
      exact ⟨_, _, rfl, refill_fetches h, fun h => absurd h (by rw [hon]; decide), fun _ => rfl⟩
    · rw [ite_eq_right h2, hw]
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ((execute_isSome c id i m.s (mem m.s.pc)).trans (hd _))
      obtain ⟨k1, k2, k3, k4⟩ := execute_keeps ho
      rw [ho]
      refine ⟨_, _, rfl, ?_, fun h => absurd h (by rw [hon]; decide), fun hu => ?_⟩
      · have k3 := k3 (hr _)
        cases o with
        | stall t e => exact refill_fetches ⟨k1.trans h.1, k2.trans h.2⟩
        | next t e => exact refill_fetches ⟨rfl, rfl⟩
        | jump g t e => exact refill_fetches ⟨rfl, rfl⟩
        | exec g t e => exact absurd k3 (by simp [Outcome.isExec])
      · have k4 := k4 (hu _)
        cases o <;> exact (withSide_clear c _ _).trans k4
  · rw [ite_eq_right h1]
    refine ⟨_, _, rfl, ?_, fun _ => rfl, fun _ => rfl⟩
    have : (m.divide c).s = m.s := by unfold Machine.divide; split <;> rfl
    rw [this]; exact h

/-! ## The block -/

/-- A read of an RX FIFO puts nothing into a latch. -/
theorem Block.get_served {b : Block} (h : ∀ m, (b.get m).s.Fetches) (bus : Option Bus) (m : Fin 3) : ((b.served bus).get m).s.Fetches := by
  unfold Block.served
  split
  · unfold Block.pop
    dsimp only
    rw [get_put]
    split
    · exact h _
    · exact h m
  · exact h m

/-- What `every_manual` asks of a program, its configurations and the machines that are on. The
words have a meaning (`defined`) and do not run data as an instruction, autopush and autopull are
off, and one machine is on, or no instruction waits for an IRQ flag or clears one. -/
structure Manual (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) : Prop where
  fits : ∀ m, (c m).Fits
  off : ∀ m, (c m).autopush = false ∧ (c m).autopull = false
  words : ∀ a, defined (mem a) = true ∧ runsData (mem a) = false
  flags : (∃ k, ∀ m, m ≠ k → on m = false) ∨ ∀ a, usesFlags (mem a) = false

/-- A program that is `Manual` is calm on every clock in which nothing waits in an instruction
latch. -/
theorem Manual.calm {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} (h : Manual c mem on) {b : Block}
    (hb : ∀ m, (b.get m).s.Fetches) (gpio : BitVec 32) : b.Calm c mem on gpio := by
  refine ⟨fun m _ => clean_of_manual (h.off m).1 (h.off m).2 _ _, ?_⟩
  have eff : ∀ m : Fin 3, (on m = false → b.effect c mem on gpio m = {}) ∧
      ((∀ a, usesFlags (mem a) = false) → (b.effect c mem on gpio m).irqClear = 0) := by
    intro m
    obtain ⟨m', e, q, -, x, y⟩ := clock_fetches (c := c m) (id := m) (mem := mem) (on := on m) (i := ⟨gpio, b.irq⟩)
      (fun a => (h.words a).1) (fun a => (h.words a).2) (hb m)
    have : b.effect c mem on gpio m = e := by unfold Block.effect; rw [q]; rfl
    rw [this]; exact ⟨x, y⟩
  have off : ∀ m : Fin 3, on m = false → (b.get m).looks (on m) m mem = 0 := by
    intro m h0
    unfold Machine.looks
    refine ite_eq_right fun h => ?_
    rcases h.1 with h | h
    · rw [(hb m).2] at h; exact Bool.false_ne_true h
    · rw [h0] at h; exact Bool.false_ne_true h.1
  intro i j hij
  rcases h.flags with ⟨k, hk⟩ | hu
  · by_cases hi : i = k
    · have hj := hk j fun h => by
        rw [hi, h] at hij; exact Nat.lt_irrefl _ (Fin.lt_def.mp hij)
      rw [off j hj, (eff j).1 hj]
      exact ⟨BitVec.and_zero, BitVec.and_zero⟩
    · rw [(eff i).1 (hk i hi)]
      exact ⟨by show (0#8 ||| 0#8) &&& _ = 0#8; simp, BitVec.zero_and⟩
  · have look : (b.get j).looks (on j) j mem = 0 := by
      unfold Machine.looks
      split
      · have hw : (b.get j).s.word mem = mem (b.get j).s.pc := by unfold State.word; rw [(hb j).1]; rfl
        have h1 := hu (b.get j).s.pc
        rw [hw]
        unfold looksAt
        refine ite_eq_right fun h => ?_
        unfold usesFlags at h1
        rcases h with h | h
        · rw [h.1, h.2] at h1; exact absurd h1 (by simp)
        · rw [h.1, h.2.2.1] at h1; exact absurd h1 (by simp)
      · rfl
    rw [look, (eff j).2 hu]
    exact ⟨BitVec.and_zero, BitVec.and_zero⟩

/-- The datasheet says what a block does on every clock of a program that is `Manual`, with any
access of the system but a forced instruction. -/
theorem Manual.clock_some {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} (h : Manual c mem on) {b : Block}
    (hb : ∀ m, (b.get m).s.Fetches) (gpio : BitVec 32) (bus : Option Bus) (nf : ∀ m w, bus ≠ some (.force m w)) :
    ∃ b', b.clock c mem on gpio bus = some b' ∧ ∀ m, (b'.get m).s.Fetches := by
  have hb' := Block.get_served hb bus
  -- every machine has a clock
  have hm := fun m : Fin 3 => clock_fetches (c := c m) (id := m) (mem := mem) (on := on m) (i := ⟨gpio, (b.served bus).irq⟩)
    (fun a => (h.words a).1) (fun a => (h.words a).2) (hb' m)
  obtain ⟨m0, e0, q0, l0, -⟩ := hm 0
  obtain ⟨m1, e1, q1, l1, -⟩ := hm 1
  obtain ⟨m2, e2, q2, l2, -⟩ := hm 2
  obtain ⟨b1, hb1, hl1⟩ : ∃ b1, (b.served bus).machines c mem on gpio = some b1 ∧ ∀ m, (b1.get m).s.Fetches := by
    unfold Block.machines
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists]
    refine ⟨_, ⟨m0, e0, q0, m1, e1, q1, m2, e2, q2, rfl⟩, fun m => ?_⟩
    match m with
    | 0 => exact l0
    | 1 => exact l1
    | 2 => exact l2
  obtain ⟨b2, hb2, hl2⟩ : ∃ b2, (match bus with | some a => b1.write c a | none => some b1) = some b2 ∧ ∀ m, (b2.get m).s.Fetches := by
    have same : ∀ irq, ∀ m : Fin 3, (Block.get { b1 with irq := irq } m).s.Fetches := fun irq m => by
      match m with
      | 0 => exact hl1 0
      | 1 => exact hl1 1
      | 2 => exact hl1 2
    cases bus with
    | none => exact ⟨b1, rfl, hl1⟩
    | some x =>
        cases x with
        | pop m => exact ⟨b1, rfl, hl1⟩
        | force m w => exact absurd rfl (nf m w)
        | clearIrq mask => exact ⟨_, rfl, same _⟩
        | forceIrq mask => exact ⟨_, rfl, same _⟩
        | push m w =>
            refine ⟨_, rfl, fun k => ?_⟩
            split
            · rw [get_put]
              split
              · exact hl1 m
              · exact hl1 k
            · exact hl1 k
  refine ⟨b2, ?_, hl2⟩
  unfold Block.clock
  rw [hb1, Option.bind_some]; exact hb2

/-- With a program that is `Manual`, the datasheet says what the block does on every clock in which
the host forces no instruction and nothing waits in a latch, and the chip and the block still hold
the same after it. -/
theorem Manual.clock {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} (h : Manual c mem on) {st : ChipState} {b : Block}
    (ha : Agree c mem on st b) (hb : ∀ m, (b.get m).s.Fetches) (pads : BitVec 20) (bus : Option Bus) (nf : ∀ m w, bus ≠ some (.force m w)) :
    ∃ b', b.clock c mem on st.pinsView bus = some b' ∧ (∀ m, (b'.get m).s.Fetches) ∧ Agree c mem on (st.step pads (bus.map Bus.op)).1 b' := by
  obtain ⟨b', h1, h2⟩ := h.clock_some hb st.pinsView bus nf
  exact ⟨b', h1, h2, ha.clock h.fits pads bus h1 (h.calm (Block.get_served hb bus) _) fun m w _ hp =>
    absurd hp (by rw [(h.off m).2]; exact Bool.false_ne_true)⟩

/-- **Every program without autopush and autopull.** A chip and a block of the RP2040 that hold the
same, with nothing in the instruction latches, run a program that is `Manual`, with any levels at
the pads and any accesses of the host but forced instructions. Then the datasheet says what the
block does on every clock, and on every clock both hold the same. -/
theorem every_manual {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} (hc : Manual c mem on) {st : ChipState} {b : Block}
    (h : Agree c mem on st b) (hb : ∀ m, (b.get m).s.Fetches) (pads : Nat → BitVec 20) (bus : Nat → Option Bus)
    (nf : ∀ t m w, bus t ≠ some (.force m w)) : ∀ n : Nat,
    ∃ b', b.run c mem on (fun t => (run st pads bus t).pinsView) bus n = some b' ∧ (∀ m, (b'.get m).s.Fetches) ∧
      Agree c mem on (run st pads bus n) b'
  | 0 => ⟨b, rfl, hb, h⟩
  | n + 1 => by
      obtain ⟨a, ha, hl, ih⟩ := every_manual hc h hb pads bus nf n
      obtain ⟨b2, h1, h2, h3⟩ := hc.clock ih hl (pads n) (bus n) (nf n)
      refine ⟨b2, ?_, h2, h3⟩
      show (b.run c mem on _ bus n).bind _ = _
      rw [ha, Option.bind_some]; exact h1

/-! ## The start -/

/-- A program memory that begins with `code`. The rest is `JMP 0`. -/
def memory (code : List (BitVec 16)) (a : BitVec 5) : BitVec 16 := code.getD a.toNat 0

/-- The chip after reset, with the program memory `mem`, the configurations `c`, the program
counters `pc`, the words `q` in the TX FIFOs and the machines that are `on`. -/
def start (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (pc : Fin 3 → BitVec 5) (q : Fin 3 → List (BitVec 32)) :
    ChipState where
  sms := #[{ pc := pc 0, tx := ⟨q 0⟩ }, { pc := pc 1, tx := ⟨q 1⟩ }, { pc := pc 2, tx := ⟨q 2⟩ }]
  cfgs := #[(c 0).chip, (c 1).chip, (c 2).chip]
  imem := Array.ofFn fun a : Fin 32 => mem (BitVec.ofFin a)
  enabled := 0#1 ++ BitVec.ofBool (on 2) ++ BitVec.ofBool (on 1) ++ BitVec.ofBool (on 0)

/-- A block of the RP2040 after reset, with the program counters `pc` and the words `q` in the TX
FIFOs. -/
def Block.start (pc : Fin 3 → BitVec 5) (q : Fin 3 → List (BitVec 32)) : Block where
  m0 := { s := { pc := pc 0, tx := q 0 } }
  m1 := { s := { pc := pc 1, tx := q 1 } }
  m2 := { s := { pc := pc 2, tx := q 2 } }

/-- After reset, the chip (`start`) and the block (`Block.start`) hold the same. -/
theorem agree_start (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (pc : Fin 3 → BitVec 5) (q : Fin 3 → List (BitVec 32)) :
    Agree c mem on (start c mem on pc q) (.start pc q) where
  size := rfl
  cfg m := by match m with | 0 | 1 | 2 => rfl
  imem := by
    funext a
    have ha : a.toNat < 32 := a.isLt
    have : (Array.ofFn fun a : Fin 32 => mem (BitVec.ofFin a)).getD a.toNat 0 = mem (BitVec.ofFin ⟨a.toNat, ha⟩) := by simp [Array.getD, ha]
    exact this.trans (congrArg mem (BitVec.eq_of_toNat_eq rfl))
  enabled m := by
    have key : ∀ x y z : Bool, (0#1 ++ BitVec.ofBool z ++ BitVec.ofBool y ++ BitVec.ofBool x : BitVec 4).getLsbD 0 = x ∧
        (0#1 ++ BitVec.ofBool z ++ BitVec.ofBool y ++ BitVec.ofBool x : BitVec 4).getLsbD 1 = y ∧
        (0#1 ++ BitVec.ofBool z ++ BitVec.ofBool y ++ BitVec.ofBool x : BitVec 4).getLsbD 2 = z := by decide
    match m with
    | 0 => exact (key _ _ _).1
    | 1 => exact (key _ _ _).2.1
    | 2 => exact (key _ _ _).2.2
  machine m := by
    match m with
    | 0 | 1 | 2 => exact ⟨rfl, fun h => h, fun _ => ⟨rfl, rfl⟩⟩
  shared := rfl

/-- Nothing waits in the latches after reset. -/
theorem fetches_start (pc : Fin 3 → BitVec 5) (q : Fin 3 → List (BitVec 32)) (m : Fin 3) : ((Block.start pc q).get m).s.Fetches := by
  match m with
  | 0 | 1 | 2 => exact ⟨rfl, rfl⟩

end Pio
