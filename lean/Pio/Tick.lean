import Pio.Exec

/-!
# One execution cycle on both machines

`tick_eq` compares one execution cycle, for every configuration that fits, every instruction word,
every state and all levels and flags. The two machines have the same registers up to one thing.
Under autopull the RP2040 fills an exhausted OSR at the end of the cycle that has exhausted it, and
Corollary at the beginning of the next instruction. `Same` compares them with that step done, and
with autopull off it's equality.

`Clean` says when the comparison holds. It always holds with autopush and autopull off. With
autopush on, no `IN` may find the RX FIFO full: there the RP2040 shifts and waits, and Corollary
waits and shifts. With autopull on, no word may reach the TX FIFO of a machine with an exhausted OSR
just before an instruction that uses the OSR: there the RP2040 needs a cycle to fill the OSR, and
Corollary doesn't.
-/

namespace Pio

open Corollary (SMState SMConfig SMEnv)

/-! ## Conditions -/

/-- The OSR is shifted out to the threshold of autopull and a word waits in the TX FIFO. Every cycle
of the RP2040 ends with a refill, so this is only so when the word has come since the last cycle. -/
def Due (c : Config) (t : State) : Prop := c.autopull = true ∧ bits c.pullThresh ≤ t.osrCount ∧ t.tx ≠ []

/-- `w` uses the OSR, its counter or the level of the TX FIFO: `OUT`, `JMP !OSRE`, `IN OSR`, `MOV`
from or to the OSR, and `MOV` from STATUS where that is the level of the TX FIFO. `PULL` is not one
of them: both machines fill the OSR then. -/
def usesOsr (c : Config) (w : BitVec 16) : Bool :=
  match (w.extractLsb' 13 3).toNat with
  | 0 => w.extractLsb' 5 3 == 7#3
  | 2 => w.extractLsb' 5 3 == 7#3
  | 3 => true
  | 5 => w.extractLsb' 5 3 == 7#3 || w.extractLsb' 0 3 == 7#3 || w.extractLsb' 0 3 == 5#3 && !c.statusSel
  | _ => false

/-- `w` is an `IN` that has to push and finds the RX FIFO full. -/
def Overflows (c : Config) (t : State) (w : BitVec 16) : Prop :=
  w.extractLsb' 13 3 = 2#3 ∧ c.autopush = true ∧ bits c.pushThresh ≤ min 32 (t.isrCount + bits (w.extractLsb' 0 5)) ∧
    ¬ t.rx.length < c.rxDepth

/-- The attempt at `w` in the state `t` is one in which the two machines do the same. -/
def Clean (c : Config) (t : State) (w : BitVec 16) : Prop := ¬ Overflows c t w ∧ (usesOsr c w = true → ¬ Due c t)

/-- Whether a refill is due can be decided. -/
instance (c : Config) (t : State) : Decidable (Due c t) := by unfold Due; infer_instance
/-- Whether an `IN` overflows can be decided. -/
instance (c : Config) (t : State) (w : BitVec 16) : Decidable (Overflows c t w) := by unfold Overflows; infer_instance
/-- Whether an attempt is clean can be decided. -/
instance (c : Config) (t : State) (w : BitVec 16) : Decidable (Clean c t w) := by unfold Clean; infer_instance

/-- With autopush and autopull off, nothing has to be asked. -/
theorem clean_of_manual {c : Config} (h1 : c.autopush = false) (h2 : c.autopull = false) (t : State) (w : BitVec 16) : Clean c t w :=
  ⟨fun h => Bool.false_ne_true (h1.symm.trans h.2.1), fun _ h => Bool.false_ne_true (h2.symm.trans h.1)⟩

/-! ## The refill -/

/-- `t` with another OSR, output shift counter and TX FIFO. -/
def State.fill (t : State) (osr : BitVec 32) (count : Nat) (tx : List (BitVec 32)) : State := { t with osr, osrCount := count, tx }

/-- An outcome with another OSR, output shift counter and TX FIFO in its state. -/
def Outcome.fill (osr : BitVec 32) (count : Nat) (tx : List (BitVec 32)) : Outcome → Outcome
  | .next t e => .next (t.fill osr count tx) e
  | .jump target t e => .jump target (t.fill osr count tx) e
  | .exec w t e => .exec w (t.fill osr count tx) e
  | .stall t e => .stall (t.fill osr count tx) e

section

variable {c : Config}

/-- If no refill is due, `refill` does nothing. -/
theorem refill_of_not_due {t : State} (h : ¬ Due c t) : refill c t = t := by
  unfold refill
  split
  · rename_i h1
    cases ht : t.tx with
    | nil => rfl
    | cons w tx => exact absurd ⟨h1.1, h1.2, by simp [ht]⟩ h
  · rfl

/-- If one is due, the first word of the TX FIFO goes into the OSR. -/
theorem refill_of_due {t : State} (h : Due c t) : refill c t = t.fill (t.tx.headD 0) 0 t.tx.tail := by
  unfold refill
  rw [ite_eq_left ⟨h.1, h.2.1⟩]
  cases ht : t.tx with
  | nil => exact absurd ht h.2.2
  | cons w tx => simp [State.fill]

/-- After a refill none is due. -/
theorem not_due_refill (t : State) : ¬ Due c (refill c t) := by
  by_cases h : Due c t
  · rw [refill_of_due h]
    intro h'
    have := h'.2.1
    have := bits_pos c.pullThresh
    simp only [State.fill] at *
    omega
  · rw [refill_of_not_due h]; exact h

/-- A second refill right after the first does nothing. -/
theorem refill_refill (t : State) : refill c (refill c t) = refill c t := refill_of_not_due (not_due_refill t)

/-- A refill changes the OSR, its counter and the TX FIFO, and depends on nothing else. -/
theorem refill_with (t : State) : ∃ a b l, refill c t = t.fill a b l := by
  by_cases h : Due c t
  · exact ⟨_, _, _, refill_of_due h⟩
  · exact ⟨t.osr, t.osrCount, t.tx, refill_of_not_due h⟩

/-- The refill of Corollary is that of the RP2040. -/
theorem read_refill (s : SMState) : read (Corollary.autopullRefill c.chip s) = refill c (read s) := by
  have h1 : c.chip.shift.autopull = c.autopull := rfl
  have h2 : Corollary.thresh c.chip.shift.pullThresh = bits c.pullThresh := rfl
  have h3 : s.tx.isEmpty = false ↔ (read s).tx ≠ [] := by simp [Corollary.Fifo.isEmpty, read]
  unfold Corollary.autopullRefill
  rw [h1, h2]
  by_cases h : Due c (read s)
  · rw [refill_of_due h, ite_eq_left ⟨h.1, h.2.1, by rw [h3.mpr h.2.2]; exact Bool.false_ne_true⟩]
    rfl
  · rw [refill_of_not_due h, ite_eq_right fun h' => h ⟨h'.1, h'.2.1, h3.mp (Bool.eq_false_iff.mpr h'.2.2)⟩]

/-- `PULL` does the refill itself. -/
theorem pull_refill (t : State) (ifEmpty block : Bool) : pull c (refill c t) ifEmpty block = pull c t ifEmpty block := by
  by_cases h : Due c t
  · rw [refill_of_due h]
    have hp := bits_pos c.pullThresh
    unfold pull
    rw [ite_eq_left (show (ifEmpty = true ∨ c.autopull = true) ∧ (t.fill _ 0 _).osrCount < bits c.pullThresh from ⟨Or.inr h.1, hp⟩),
      ite_eq_right (show ¬ ((ifEmpty = true ∨ c.autopull = true) ∧ t.osrCount < bits c.pullThresh) from fun h' => by have := h.2.1; omega)]
    cases ht : t.tx with
    | nil => exact absurd ht h.2.2
    | cons w tx => simp [State.fill]
  · rw [refill_of_not_due h]

end

/-! ## Instructions that do not use the OSR -/

section

variable (c : Config) (id : Nat) (i : Inputs) (t : State) (a : BitVec 32) (b : Nat) (l : List (BitVec 32))

/-- An instruction that does not use the OSR, and is not a `PULL`, does the same with any OSR,
counter and TX FIFO, and leaves them. -/
theorem execute_fill (w : BitVec 16) (hu : usesOsr c w = false) (hp : ¬ (w.extractLsb' 13 3 = 4#3 ∧ w.getLsbD 7 = true)) :
    execute c id i (t.fill a b l) w = (execute c id i t w).map (Outcome.fill a b l) := by
  have go : ∀ (p : Bool) (g : BitVec 5) (t : State), (if p then Outcome.jump g (t.fill a b l) {} else .next (t.fill a b l) {}) =
      (if p then Outcome.jump g t {} else .next t {}).fill a b l := by
    intro p g t; cases p <;> rfl
  unfold execute
  unfold usesOsr at hu
  generalize w.extractLsb' 13 3 = op at hu hp ⊢
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.reduceToNat, Bool.true_eq_false] at hu ⊢
  · -- JMP
    generalize w.extractLsb' 0 5 = g
    generalize w.extractLsb' 5 3 = f at hu ⊢
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact congrArg some (go (t.x == 0) g t)
    · exact congrArg some (go (t.x != 0) g { t with x := t.x - 1 })
    · exact congrArg some (go (t.y == 0) g t)
    · exact congrArg some (go (t.y != 0) g { t with y := t.y - 1 })
    · exact congrArg some (go (t.x != t.y) g t)
    · exact congrArg some (go (i.gpio.getLsbD c.jmpPin.toNat) g t)
    · simp at hu
  · -- WAIT
    generalize w.extractLsb' 0 5 = g
    generalize w.extractLsb' 5 2 = f
    rcases cases2 f with rfl | rfl | rfl | rfl <;> simp only [wait, BitVec.reduceToNat, Option.map_some, Option.map_none, Option.some.injEq] <;>
      split <;> rfl
  · -- IN
    generalize w.extractLsb' 0 5 = g
    generalize w.extractLsb' 5 3 = f at hu ⊢
    have key : ∀ v : BitVec 32, shiftIn c (t.fill a b l) (bits g) v = (shiftIn c t (bits g) v).fill a b l := by
      intro v
      have e1 : (t.fill a b l).pushWaiting = t.pushWaiting := rfl
      have e2 : (t.fill a b l).isr = t.isr := rfl
      have e3 : (t.fill a b l).isrCount = t.isrCount := rfl
      have e4 : (t.fill a b l).rx = t.rx := rfl
      unfold shiftIn
      rw [e1, e2, e3, e4]
      dsimp only
      repeat' split
      all_goals rfl
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrArg some (key _)
    · exact congrArg some (key _)
    · exact congrArg some (key _)
    · exact congrArg some (key _)
    · rfl
    · rfl
    · exact congrArg some (key _)
    · simp at hu
  · -- PUSH
    have h7 : w.getLsbD 7 = false := by simpa using hp
    split
    · rfl
    · rw [h7]
      simp only [Bool.false_eq_true, ite_false, Option.map_some, Option.some.injEq]
      unfold push
      have e1 : (t.fill a b l).rx = t.rx := rfl
      have e2 : (t.fill a b l).isrCount = t.isrCount := rfl
      rw [e1, e2]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
  · -- MOV
    generalize w.extractLsb' 5 3 = f at hu ⊢
    generalize w.extractLsb' 3 2 = p
    generalize w.extractLsb' 0 3 = q at hu ⊢
    have key : ∀ v : BitVec 32, movTo c (t.fill a b l) v f.toNat = (movTo c t v f.toNat).map (Outcome.fill a b l) := by
      intro v
      rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp at hu
    have key' : ∀ v : BitVec 32, ((movOperation v p.toNat).bind fun v => movTo c (t.fill a b l) v f.toNat) =
        ((movOperation v p.toNat).bind fun v => movTo c t v f.toNat).map (Outcome.fill a b l) := by
      intro v
      rcases cases2 p with rfl | rfl | rfl | rfl
      · exact key v
      · exact key (~~~v)
      · exact key v.reverse
      · rfl
    rcases cases3 q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key' _
    · exact key' _
    · exact key' _
    · exact key' _
    · rfl
    · have hs : c.statusSel = true := by
        cases hs : c.statusSel
        · simp [hs] at hu
        · rfl
      unfold mov movSource
      simp only [BitVec.reduceToNat, Option.bind_some, hs, ite_true]
      exact key' _
    · exact key' _
    · simp at hu
  · -- IRQ
    split
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      unfold irq
      have e : (t.fill a b l).irqWaiting = t.irqWaiting := rfl
      rw [e]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split <;> rfl
  · -- SET
    generalize w.extractLsb' 0 5 = g
    generalize w.extractLsb' 5 3 = f
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end

/-! ## Any instruction -/

/-- What Corollary's decoder reads from the fields of a word, for each opcode. -/
theorem decode_op (w : BitVec 16) : (Corollary.decode w).op =
    match (w.extractLsb' 13 3).toNat with
    | 0 => .jmp (.ofBits (w.extractLsb' 5 3)) (w.extractLsb' 0 5)
    | 1 => .wait (w.getLsbD 7) (.ofBits (w.extractLsb' 5 2)) (w.extractLsb' 0 5)
    | 2 => .in_ (.ofBits (w.extractLsb' 5 3)) (w.extractLsb' 0 5)
    | 3 => .out (.ofBits (w.extractLsb' 5 3)) (w.extractLsb' 0 5)
    | 4 => if w.getLsbD 7 then .pull (w.getLsbD 6) (w.getLsbD 5) (w.extractLsb' 0 5)
        else .push (w.getLsbD 6) (w.getLsbD 5) (w.extractLsb' 0 5)
    | 5 => .mov (.ofBits (w.extractLsb' 5 3)) (.ofBits (w.extractLsb' 3 2)) (.ofBits (w.extractLsb' 0 3))
    | 6 => .irq (w.getLsbD 7) (w.getLsbD 6) (w.getLsbD 5) (w.extractLsb' 0 5)
    | _ => .set (.ofBits (w.extractLsb' 5 3)) (w.extractLsb' 0 5) := by
  show Corollary.decodeOp w = _
  unfold Corollary.decodeOp
  dsimp only
  generalize w.extractLsb' 13 3 = op
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- One attempt at an instruction, for every word that the datasheet gives a meaning. -/
theorem exec_eq {c : Config} (hc : c.Fits) (id : Nat) (env : SMEnv) (sh : Corollary.Shared) (s : SMState) (w : BitVec 16) {o : Outcome}
    (h : execute c id ⟨env.pinsIn, sh.irq⟩ (read s) w = some o) (clean : Clean c (read s) w) :
    Meets (Corollary.execOp c.chip id env sh s (Corollary.decode w).op) sh o := by
  rw [decode_op]
  obtain ⟨h1, h2⟩ := clean
  unfold execute at h
  unfold Overflows at h1
  unfold usesOsr at h2
  generalize w.extractLsb' 13 3 = op at h h1 h2 ⊢
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] at h h2 ⊢
  · rw [Option.some.injEq] at h
    subst h
    exact jmp_eq c env sh s _ _
  · exact wait_eq c id env sh s _ _ _ h
  · refine in_eq c env sh s hc _ _ h fun a b => ?_
    have := rxDepth_eq hc
    exact Decidable.byContradiction fun h' => h1 ⟨rfl, a, b, by rw [this]; exact h'⟩
  · rw [Option.some.injEq] at h
    subst h
    exact out_eq c sh s _ _ fun a b => Decidable.byContradiction fun h' => h2 trivial ⟨a, b, h'⟩
  · split at h
    · exact absurd h (by simp)
    · cases h7 : w.getLsbD 7 <;> rw [h7] at h <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at h ⊢ <;> subst h
      · exact push_eq c sh s hc _ _
      · exact pull_eq c sh s _ _
  · exact mov_eq c env sh s hc _ _ _ h
  · split at h
    · exact absurd h (by simp)
    · rw [Option.some.injEq] at h
      subst h
      exact irq_eq id env sh s _ _ _
  · exact set_eq c sh s hc _ _ h

/-! ## Delay and side-set -/

/-- How many bits of the delay/side-set field are for the side-set and how many for the delay, on
both. -/
theorem chip_side {c : Config} (hc : c.Fits) :
    min c.chip.pins.sidesetCount.toNat 5 = c.sidesetCount.toNat - (if c.sideEn then 1 else 0) ∧
      (if c.sideEn then 4 else 5) - min c.chip.pins.sidesetCount.toNat 5 = 5 - c.sidesetCount.toNat := by
  have h1 : ∀ n : BitVec 3, n ≠ 0 → (n - 1).toNat = n.toNat - 1 ∧ 1 ≤ n.toNat := by decide
  have h0 : ∀ n : BitVec 3, (n - 0).toNat = n.toNat := by decide
  have h5 := hc.2.2.2.2.2.1
  have hn := hc.2.2.2.2.2.2.1
  show min (c.sidesetCount - (if c.sideEn then 1 else 0)).toNat 5 = _ ∧ _ - min (c.sidesetCount - (if c.sideEn then 1 else 0)).toNat 5 = _
  cases he : c.sideEn
  · simp only [Bool.false_eq_true, ite_false, h0]
    omega
  · obtain ⟨h2, h3⟩ := h1 c.sidesetCount (hn he)
    simp only [ite_true, h2]
    omega

/-- An instruction has the same delay on both. -/
theorem delay_eq {c : Config} (hc : c.Fits) (w : BitVec 16) : (Corollary.splitDs c.chip (Corollary.decode w).ds).delay = delayOf c w := by
  show (w.extractLsb' 8 5).toNat % 2 ^ ((if c.sideEn then 4 else 5) - min c.chip.pins.sidesetCount.toNat 5) = _
  rw [(chip_side hc).2]
  rfl

/-- Two writes, one after the other, are one write. -/
theorem put_put (m1 d1 m2 d2 r : BitVec 32) : put m2 d2 (put m1 d1 r) = put (m1 ||| m2) (put m2 d2 d1) r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [put, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases m1.getLsbD i <;> cases m2.getLsbD i <;> simp

/-- A group of no pins has an empty mask. -/
theorem pins_none (b : BitVec 5) : pins b 0 = 0#32 := by
  revert b; decide

/-- Corollary writes up to five pins as the specification does. -/
theorem writeSide_eq {n : Nat} (h : n ≤ 5) (b : BitVec 5) (v r : BitVec 32) : Corollary.writePins b n v r = put (pins b n) (onPins b v) r := by
  have := lowMask_five ⟨n, by omega⟩
  simp only [Corollary.writePins, put, pins, onPins]
  rw [this]

/-- Corollary writes the side-set over what the instruction itself has written, as the specification
does. -/
theorem side_eq {c : Config} (hc : c.Fits) (w : BitVec 16) (e : Effect) (sh : Corollary.Shared) :
    Corollary.applySideSet c.chip (Corollary.splitDs c.chip (Corollary.decode w).ds) (e.apply sh) = (withSide c w e).apply sh := by
  obtain ⟨hs1, hs2⟩ := chip_side hc
  have h5 := hc.2.2.2.2.2.1
  have hbit : w.getLsbD 12 = (w.extractLsb' 8 5).getLsbD 4 := by simp
  have hds : (w.extractLsb' 8 5).toNat < 32 := (w.extractLsb' 8 5).isLt
  have hsplit : Corollary.splitDs c.chip (Corollary.decode w).ds =
      { sideEnable := if c.sideEn then w.getLsbD 12 else decide (c.sidesetCount.toNat - (if c.sideEn then 1 else 0) > 0)
        sideData := BitVec.ofNat 5 ((w.extractLsb' 8 5).toNat / 2 ^ (5 - c.sidesetCount.toNat) %
          2 ^ (c.sidesetCount.toNat - (if c.sideEn then 1 else 0)))
        delay := delayOf c w } := by
    have hd := delay_eq hc w
    unfold Corollary.splitDs at hd ⊢
    simp only at hd ⊢
    rw [hd, Corollary.DsSplit.mk.injEq]
    refine ⟨?_, ?_, rfl⟩
    · rw [hs1, hbit]; rfl
    · rw [← Nat.shiftRight_eq_div_pow]
      show BitVec.ofNat 5 (((w.extractLsb' 8 5).toNat >>> ((if c.sideEn then 4 else 5) - min c.chip.pins.sidesetCount.toNat 5)) %
        2 ^ min c.chip.pins.sidesetCount.toNat 5) = _
      rw [hs2, hs1]
  -- a side-set of `n` pins with the data `d`
  have key : ∀ n d : Nat, n ≤ 5 → d < 32 →
      (if n > 0 then
        (if c.sidePindir then { e.apply sh with pinsDir := Corollary.writePins c.sidesetBase n ((BitVec.ofNat 5 d).setWidth 32) (e.apply sh).pinsDir }
          else { e.apply sh with pinsOut := Corollary.writePins c.sidesetBase n ((BitVec.ofNat 5 d).setWidth 32) (e.apply sh).pinsOut })
        else e.apply sh) =
      (if c.sidePindir then
          { e with dirMask := e.dirMask ||| pins c.sidesetBase n
                   dirData := put (pins c.sidesetBase n) (onPins c.sidesetBase (BitVec.ofNat 32 d)) e.dirData }
        else { e with outMask := e.outMask ||| pins c.sidesetBase n
                      outData := put (pins c.sidesetBase n) (onPins c.sidesetBase (BitVec.ofNat 32 d)) e.outData } : Effect).apply sh := by
    intro n d hn hd
    have hv : (BitVec.ofNat 5 d).setWidth 32 = BitVec.ofNat 32 d := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [hv]
    by_cases h0 : n > 0
    · rw [ite_eq_left h0]
      cases c.sidePindir
      · simp only [Bool.false_eq_true, ite_false, writeSide_eq hn, Effect.apply, put_put]
      · simp only [ite_true, writeSide_eq hn, Effect.apply, put_put]
    · have h0 : n = 0 := by omega
      subst h0
      rw [ite_eq_right (by omega), pins_none]
      cases c.sidePindir <;> simp only [Bool.false_eq_true, ite_false, ite_true, put_zero, Effect.apply, BitVec.or_zero]
  have hcount : min c.chip.pins.sidesetCount.toNat 5 = _ := hs1
  rw [hsplit]
  unfold Corollary.applySideSet withSide sideOf
  dsimp only
  rw [hcount]
  by_cases hz : c.sidesetCount = 0
  · have h0 : c.sidesetCount.toNat = 0 := by rw [hz]; rfl
    rw [ite_eq_left hz, h0, Nat.zero_sub]
    exact ite_eq_right (by simp)
  · rw [ite_eq_right hz]
    have hpos : 0 < c.sidesetCount.toNat := by
      apply Nat.pos_of_ne_zero
      intro h; exact hz (BitVec.eq_of_toNat_eq (by simpa using h))
    cases he : c.sideEn
    · simp only [Bool.false_eq_true, ite_false, Nat.sub_zero]
      have hlt : (w.extractLsb' 8 5).toNat / 2 ^ (5 - c.sidesetCount.toNat) < 2 ^ c.sidesetCount.toNat := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
        rw [show c.sidesetCount.toNat + (5 - c.sidesetCount.toNat) = 5 by omega]
        exact hds
      rw [Nat.mod_eq_of_lt hlt]
      have := key c.sidesetCount.toNat ((w.extractLsb' 8 5).toNat / 2 ^ (5 - c.sidesetCount.toNat)) h5
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hds)
      rw [ite_eq_left hpos] at this
      rw [ite_eq_left (by simp [hpos])]
      exact this
    · simp only [ite_true]
      cases hb : w.getLsbD 12
      · simp
      · have hlt : (w.extractLsb' 8 5).toNat / 2 ^ (5 - c.sidesetCount.toNat) % 2 ^ (c.sidesetCount.toNat - 1) < 32 :=
          Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hds)
        have := key (c.sidesetCount.toNat - 1) _ (by omega) hlt
        simp only [true_and, ite_true]
        exact this

/-! ## The cycle -/

/-- The end of an execution cycle of the chip (`SM.tick`), for the result `r` of an attempt from the
state `s`. -/
def conclude (cfg : SMConfig) (split : Corollary.DsSplit) (s : SMState) (r : Corollary.ExecResult) : SMState × Corollary.Shared :=
  let r := { r with sh := Corollary.applySideSet cfg split r.sh }
  if r.stalled then ({ r.s with stalled := true }, r.sh)
  else
    let fromExec := s.execPending.isSome
    let pcNext : BitVec 5 :=
      match r.jumpTo with
      | some t => t
      | none => if fromExec then s.pc else if s.pc = cfg.exec.wrapTop then cfg.exec.wrapBottom else s.pc + 1
    ({ r.s with
        pc := pcNext
        delay := if s.hostExec ∨ r.execNext.isSome then 0 else split.delay
        execPending := r.execNext
        hostExec := false
        irqSetDone := false
        stalled := false }, r.sh)

/-- An execution cycle of the chip in which the machine attempts an instruction: the refill of the
OSR if autopull is due (a `pull` does without), then the instruction, then the end of the cycle
(`conclude`). -/
theorem tick_attempt (cfg : SMConfig) (id : Nat) (env : SMEnv) (sh : Corollary.Shared) {s s0 : SMState} {w : BitVec 16}
    (h : ¬ (s.delay > 0 ∧ ¬ s.hostExec = true)) (hw : s.currentWord env = w)
    (h0 : (if (match (Corollary.decode w).op with | .pull .. => true | _ => false) = true then s else Corollary.autopullRefill cfg s) = s0) :
    Corollary.SM.tick cfg id env sh s =
      conclude cfg (Corollary.splitDs cfg (Corollary.decode w).ds) s0 (Corollary.execOp cfg id env sh s0 (Corollary.decode w).op) := by
  subst hw h0
  unfold Corollary.SM.tick
  rw [ite_eq_right h]
  rfl

/-- The end of a cycle, up to the refill of the RP2040. -/
theorem finish_eq {c : Config} (hc : c.Fits) (w : BitVec 16) (sh : Corollary.Shared) (s : SMState) {r : Corollary.ExecResult} {o : Outcome}
    (h : Meets r sh o) :
    refill c (read (conclude c.chip (Corollary.splitDs c.chip (Corollary.decode w).ds) s r).1) = (finish c (read s) w o).1 ∧
      (conclude c.chip (Corollary.splitDs c.chip (Corollary.decode w).ds) s r).2 = (finish c (read s) w o).2.apply sh := by
  obtain ⟨rs, rsh, rst, rj, re⟩ := r
  have hd := delay_eq hc w
  have forced : (if s.hostExec = true ∨ (none : Option (BitVec 16)).isSome = true then 0 else delayOf c w) =
      if s.hostExec = true then 0 else delayOf c w := by simp
  cases o with
  | stall t e =>
      obtain ⟨h1, h2, h3⟩ := h
      simp only at h1 h2 h3
      subst h1 h2 h3
      exact ⟨rfl, side_eq hc w e sh⟩
  | next t e =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only at h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      refine ⟨congrArg (refill c) ?_, side_eq hc w e sh⟩
      show ({ read rs with
        pc := if s.execPending.isSome then s.pc else if s.pc = c.wrapTop then c.wrapBottom else s.pc + 1
        delay := if s.hostExec = true ∨ (none : Option (BitVec 16)).isSome = true then 0 else (Corollary.splitDs c.chip (Corollary.decode w).ds).delay
        latch := none, forced := false, irqWaiting := false } : State) = _
      rw [hd, forced]
      rfl
  | jump target t e =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only at h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      refine ⟨congrArg (refill c) ?_, side_eq hc w e sh⟩
      show ({ read rs with
        pc := target
        delay := if s.hostExec = true ∨ (none : Option (BitVec 16)).isSome = true then 0 else (Corollary.splitDs c.chip (Corollary.decode w).ds).delay
        latch := none, forced := false, irqWaiting := false } : State) = _
      rw [hd, forced]
      rfl
  | exec next t e =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only at h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      refine ⟨congrArg (refill c) ?_, side_eq hc w e sh⟩
      show ({ read rs with
        pc := if s.execPending.isSome then s.pc else if s.pc = c.wrapTop then c.wrapBottom else s.pc + 1
        delay := if s.hostExec = true ∨ (some next).isSome = true then 0 else (Corollary.splitDs c.chip (Corollary.decode w).ds).delay
        latch := some next, forced := false, irqWaiting := false } : State) = _
      rw [ite_eq_left (Or.inr (show (some next).isSome = true from rfl))]
      rfl

/-- Corollary decodes a word as a `PULL` when its opcode (bits 15 to 13) is 4 and bit 7 is set, and
only then. -/
theorem isPull_eq (w : BitVec 16) : (match (Corollary.decode w).op with | .pull .. => true | _ => false) =
    decide (w.extractLsb' 13 3 = 4#3 ∧ w.getLsbD 7 = true) := by
  rw [decode_op]
  generalize w.extractLsb' 13 3 = op
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h7 : w.getLsbD 7 <;> simp

/-- The registers of the two machines are the same once a refill that is due is done. With autopull
off, they are the same (`same_iff`). -/
def Same (c : Config) (s : SMState) (t : State) : Prop := refill c (read s) = refill c t

/-- With autopull off a refill does nothing. -/
theorem refill_off {c : Config} (h : c.autopull = false) (t : State) : refill c t = t :=
  refill_of_not_due fun h' => Bool.false_ne_true (h.symm.trans h'.1)

/-- With autopull off, two machines are the `Same` if all their registers are equal. -/
theorem same_iff {c : Config} (h : c.autopull = false) (s : SMState) (t : State) : Same c s t ↔ read s = t := by
  rw [Same, refill_off h, refill_off h]

/-- A refill and a change `g` of other registers commute. -/
theorem refill_comm {c : Config} (g : State → State) (h : ∀ t a b l, g (t.fill a b l) = (g t).fill a b l)
    (h1 : ∀ t, (g t).osrCount = t.osrCount) (h2 : ∀ t, (g t).tx = t.tx) (t : State) : refill c (g t) = g (refill c t) := by
  have hd : Due c (g t) ↔ Due c t := by unfold Due; rw [h1, h2]
  by_cases h3 : Due c t
  · rw [refill_of_due h3, refill_of_due (hd.mpr h3), h2, h]
  · rw [refill_of_not_due h3, refill_of_not_due fun h => h3 (hd.mp h)]

/-- Every cycle of the RP2040 ends with a refill. -/
theorem not_due_cycle {c : Config} {id : Nat} {mem : BitVec 5 → BitVec 16} {i : Inputs} {t t' : State} {e : Effect}
    (h : cycle c id mem i t = some (t', e)) : ¬ Due c t' := by
  unfold cycle at h
  split at h
  · rw [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact not_due_refill _
  · obtain ⟨o, -, h⟩ := Option.map_eq_some_iff.mp h
    have h1 : (finish c t (t.word mem) o).1 = t' := congrArg Prod.fst h
    rw [← h1]
    cases o <;> exact not_due_refill _

/-- What `Same` says about the registers that a refill does not change. -/
theorem Same.fields {c : Config} {s : SMState} {t : State} (h : Same c s t) :
    s.pc = t.pc ∧ s.delay = t.delay ∧ s.hostExec = t.forced ∧ s.execPending = t.latch ∧ s.rx.data = t.rx := by
  obtain ⟨a, b, l, h1⟩ := refill_with (c := c) (read s)
  obtain ⟨a', b', l', h2⟩ := refill_with (c := c) t
  rw [Same, h1, h2] at h
  exact ⟨congrArg State.pc h, congrArg State.delay h, congrArg State.forced h, congrArg State.latch h, congrArg State.rx h⟩

/-- A refill that was still due after an instruction which does not use the OSR. -/
theorem finish_fill {c : Config} {t : State} (hd : Due c t) {o : Outcome} (w : BitVec 16)
    (ho : o = o.fill t.osr t.osrCount t.tx) :
    finish c (refill c t) w (o.fill (t.tx.headD 0) 0 t.tx.tail) = finish c t w o := by
  have key : ∀ u : State, u.osrCount = t.osrCount → u.tx = t.tx → refill c (u.fill (t.tx.headD 0) 0 t.tx.tail) = refill c u := by
    intro u h1 h2
    have hu : Due c u := ⟨hd.1, by rw [h1]; exact hd.2.1, by rw [h2]; exact hd.2.2⟩
    rw [refill_of_due hu, h2]
    refine refill_of_not_due fun h => ?_
    have := bits_pos c.pullThresh
    have := h.2.1
    simp only [State.fill] at this
    omega
  rw [refill_of_due hd, ho]
  cases o with
  | stall u e => exact congrArg (·, _) (key (u.fill t.osr t.osrCount t.tx) rfl rfl)
  | next u e => exact congrArg (·, _) (key { u.fill t.osr t.osrCount t.tx with pc := _, delay := _, latch := _, forced := _, irqWaiting := _ } rfl rfl)
  | jump g u e => exact congrArg (·, _) (key { u.fill t.osr t.osrCount t.tx with pc := _, delay := _, latch := _, forced := _, irqWaiting := _ } rfl rfl)
  | exec g u e => exact congrArg (·, _) (key { u.fill t.osr t.osrCount t.tx with pc := _, delay := _, latch := _, forced := _, irqWaiting := _ } rfl rfl)

/-- A state with its own values filled in is the same state. -/
theorem fill_self (t : State) : t.fill t.osr t.osrCount t.tx = t := rfl

/-- **One execution cycle.** For every configuration that fits, every program memory, every state
and all levels and flags: if the RP2040 goes from `t` to `t'` with the effect `e`, then Corollary
goes from the same registers to the same registers, with the same effect on the pins and flags.
`clean` is only asked of cycles that attempt an instruction, and holds when autopush and autopull
are off (`clean_of_manual`). -/
theorem tick_eq {c : Config} (hc : c.Fits) (id : Nat) (mem : BitVec 5 → BitVec 16) (gpio : BitVec 32) (sh : Corollary.Shared) {s : SMState}
    {t t' : State} {e : Effect} (hs : Same c s t) (h : cycle c id mem ⟨gpio, sh.irq⟩ t = some (t', e))
    (clean : ¬ t.Idle → Clean c t (t.word mem)) :
    Same c (Corollary.SM.tick c.chip id ⟨gpio, mem⟩ sh s).1 t' ∧ (Corollary.SM.tick c.chip id ⟨gpio, mem⟩ sh s).2 = e.apply sh := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hs.fields
  unfold cycle at h
  by_cases hi : t.Idle
  · rw [ite_eq_left hi, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hs' : s.delay > 0 ∧ ¬ s.hostExec = true := by
      rw [f2, f3, hi.2]; exact ⟨Nat.pos_of_ne_zero hi.1, Bool.false_ne_true⟩
    unfold Corollary.SM.tick
    rw [ite_eq_left hs']
    refine ⟨?_, (apply_nothing sh).symm⟩
    show refill c { read s with delay := s.delay - 1 } = refill c (refill c { t with delay := t.delay - 1 })
    have := refill_comm (c := c) (fun u => { u with delay := t.delay - 1 }) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rw [refill_refill, f2, this (read s), this t, show refill c (read s) = refill c t from hs]
  · rw [ite_eq_right hi] at h
    have hs' : ¬ (s.delay > 0 ∧ ¬ s.hostExec = true) := by
      rw [f2, f3]
      intro h'
      exact hi ⟨by omega, by simpa using h'.2⟩
    obtain ⟨o, ho, hf⟩ := Option.map_eq_some_iff.mp h
    have hw : s.currentWord ⟨gpio, mem⟩ = t.word mem := by
      unfold SMState.currentWord State.word
      rw [f4, f1]
      cases t.latch <;> rfl
    have ht := fun s0 => tick_attempt c.chip id ⟨gpio, mem⟩ sh (s0 := s0) hs' hw
    have hclean := clean hi
    generalize t.word mem = w at *
    have same : ∀ {s0 : SMState} {u : State} {o' : Outcome}, Corollary.SM.tick c.chip id ⟨gpio, mem⟩ sh s =
          conclude c.chip (Corollary.splitDs c.chip (Corollary.decode w).ds) s0 (Corollary.execOp c.chip id ⟨gpio, mem⟩ sh s0 (Corollary.decode w).op) →
        read s0 = u → Meets (Corollary.execOp c.chip id ⟨gpio, mem⟩ sh s0 (Corollary.decode w).op) sh o' → finish c u w o' = finish c t w o →
        Same c (Corollary.SM.tick c.chip id ⟨gpio, mem⟩ sh s).1 t' ∧ (Corollary.SM.tick c.chip id ⟨gpio, mem⟩ sh s).2 = e.apply sh := by
      intro s0 u o' h1 h2 h3 h4
      obtain ⟨g1, g2⟩ := finish_eq hc w sh s0 h3
      rw [h2, h4, hf] at g1 g2
      rw [h1]
      refine ⟨?_, g2⟩
      show refill c _ = refill c t'
      have : refill c t' = t' := by
        have : t' = (finish c t w o).1 := by rw [hf]
        rw [this]
        cases o <;> exact refill_refill _
      rw [this]
      exact g1
    by_cases hp : w.extractLsb' 13 3 = 4#3 ∧ w.getLsbD 7 = true
    · -- PULL
      have h0 := ht s (by rw [isPull_eq, decide_eq_true hp]; rfl)
      have hx : execute c id ⟨gpio, sh.irq⟩ (read s) w = some o := by
        rw [← ho]
        unfold execute
        rw [hp.1, hp.2]
        simp only [BitVec.reduceToNat, ite_true]
        rw [← pull_refill (read s), show refill c (read s) = refill c t from hs, pull_refill]
      have hu : usesOsr c w = false := by unfold usesOsr; rw [hp.1]; rfl
      have hc' : Clean c (read s) w := ⟨fun h' => by have := h'.1; rw [hp.1] at this; exact absurd this (by decide),
        fun h' => absurd h' (by rw [hu]; exact Bool.false_ne_true)⟩
      refine same h0 rfl (exec_eq hc id ⟨gpio, mem⟩ sh s w hx hc') ?_
      have e1 : (read s).pc = t.pc := f1
      have e2 : (read s).forced = t.forced := f3
      have e3 : (read s).latch = t.latch := f4
      cases o <;> simp only [finish, e1, e2, e3]
    · have h0 := ht (Corollary.autopullRefill c.chip s) (by rw [isPull_eq, decide_eq_false hp]; rfl)
      have hr : read (Corollary.autopullRefill c.chip s) = refill c t := by rw [read_refill]; exact hs
      have over : ∀ u : State, u.rx = t.rx → u.isrCount = t.isrCount → ¬ Overflows c u w := by
        intro u h1 h2 h'
        refine hclean.1 ⟨h'.1, h'.2.1, ?_, ?_⟩
        · rw [← h2]; exact h'.2.2.1
        · rw [← h1]; exact h'.2.2.2
      by_cases hd : Due c t
      · -- the word has just come, and the instruction does not use the OSR
        have hu : usesOsr c w = false := by
          cases h' : usesOsr c w
          · rfl
          · exact absurd hd (hclean.2 h')
        have hfill := execute_fill c id ⟨gpio, sh.irq⟩ t (t.tx.headD 0) 0 t.tx.tail w hu hp
        have hself := execute_fill c id ⟨gpio, sh.irq⟩ t t.osr t.osrCount t.tx w hu hp
        rw [fill_self, ho, Option.map_some, Option.some.injEq] at hself
        rw [ho, ← refill_of_due hd, Option.map_some] at hfill
        have hc' : Clean c (refill c t) w := by
          refine ⟨?_, fun h' => absurd h' (by rw [hu]; exact Bool.false_ne_true)⟩
          rw [refill_of_due hd]; exact over _ rfl rfl
        rw [← hr] at hfill hc'
        exact same h0 hr (exec_eq hc id ⟨gpio, mem⟩ sh _ w hfill hc') (finish_fill hd w hself)
      · have hr' : read (Corollary.autopullRefill c.chip s) = t := by rw [hr, refill_of_not_due hd]
        have hx : execute c id ⟨gpio, sh.irq⟩ (read (Corollary.autopullRefill c.chip s)) w = some o := by rw [hr']; exact ho
        have hc' : Clean c (read (Corollary.autopullRefill c.chip s)) w := by rw [hr']; exact hclean
        exact same h0 hr' (exec_eq hc id ⟨gpio, mem⟩ sh _ w hx hc') rfl

end Pio
