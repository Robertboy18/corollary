import Pio.Tick
import Corollary.Lanes.Check

/-!
# Comparing programs on both machines

`every` compares the chip with a PIO block of the RP2040 (`Pio.Spec`) over any number of clocks.
It's for all contents of the program memory, all configurations that fit, all levels at the pads and
all accesses of the host. In every clock both hold the same registers, FIFOs, pins, pin directions
and IRQ flags (`Agree`), as long as the clocks before were `Calm` and the host wrote no word to a
machine with autopull whose TX FIFO was full on the chip.

`Calm` names the places where the two differ. Two of them are about one machine (`Clean`): an `IN`
with autopush that finds its FIFO full, and an instruction that uses the OSR just when a word ends
an autopull stall. The third one is an IRQ flag that one machine changes in the same clock in which
a higher-numbered machine looks at it, or sets in the clock in which a higher-numbered machine
clears it. `Pio/Differences.lean` has a program for each condition.

`every_manual` (`Pio/Manual.lean`) has none of them. It asks that autopush and autopull are off,
that the datasheet gives every word a meaning and none runs data as an instruction, and that one
machine is on, or no instruction waits for a flag or clears one.
-/

namespace Pio

open Corollary (SMState SMConfig SMEnv ChipState HostOp)

/-! ## The flag that an instruction looks at -/

/-- Flag `k` is in its own mask. -/
theorem getLsbD_flag {k : Nat} (hk : k < 8) : (flag k).getLsbD k = true := by
  have : ∀ k : Fin 8, (flag k).getLsbD k = true := by decide
  exact this ⟨k, hk⟩

/-- Every index means one of the eight flags. -/
theorem flagOf_lt (id : Nat) (index : BitVec 5) : flagOf id index < 8 := by
  have := (index.getLsbD 2).toNat_le
  unfold flagOf
  split <;> omega

/-- The flag that an attempt at `w` looks at, as a mask: `WAIT IRQ`, and `IRQ WAIT` once it has
raised its flag. -/
def looksAt (id : Nat) (s : State) (w : BitVec 16) : BitVec 8 :=
  if w.extractLsb' 13 3 = 1#3 ∧ w.extractLsb' 5 2 = 2#2 ∨
      w.extractLsb' 13 3 = 6#3 ∧ w.getLsbD 6 = false ∧ w.getLsbD 5 = true ∧ s.irqWaiting = true then
    flag (flagOf id (w.extractLsb' 0 5))
  else 0

/-- An attempt at an instruction depends on no IRQ flag but the one of `looksAt`. -/
theorem execute_flags (c : Config) (id : Nat) (g : BitVec 32) {f f' : BitVec 8} (s : State) (w : BitVec 16)
    (h : f &&& looksAt id s w = f' &&& looksAt id s w) : execute c id ⟨g, f⟩ s w = execute c id ⟨g, f'⟩ s w := by
  have look : ∀ k, k < 8 → f &&& flag k = f' &&& flag k → f.getLsbD k = f'.getLsbD k := by
    intro k hk h
    have := congrArg (·.getLsbD k) h
    simpa [BitVec.getLsbD_and, getLsbD_flag hk] using this
  unfold execute
  unfold looksAt at h
  generalize w.extractLsb' 13 3 = op at h ⊢
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.reduceToNat]
  · rfl
  · generalize w.extractLsb' 5 2 = q at h ⊢
    rcases cases2 q with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩)] at h
      have := look _ (flagOf_lt _ _) h
      simp only [wait, BitVec.reduceToNat, this]
    · rfl
  · rfl
  · rfl
  · unfold irq
    cases h6 : w.getLsbD 6
    · cases h5 : w.getLsbD 5
      · rfl
      · cases hw : s.irqWaiting
        · rfl
        · rw [ite_eq_left (Or.inr ⟨rfl, h6, h5, hw⟩)] at h
          have := look _ (flagOf_lt _ _) h
          simp only [this]
    · rfl

/-! ## One machine in one clock -/

/-- In this clock the machine attempts an instruction: its divider gives a pulse while it is on, or
an instruction was forced, and it is not in a delay. -/
def Machine.Tries (m : Machine) (on : Bool) : Prop := (m.s.forced = true ∨ on = true ∧ m.count ≤ 1) ∧ ¬ m.s.Idle

/-- Whether a machine attempts an instruction (`Machine.Tries`) can be decided. -/
instance (m : Machine) (on : Bool) : Decidable (m.Tries on) := by unfold Machine.Tries; infer_instance

/-- The flag that machine `id` looks at in this clock, as a mask. -/
def Machine.looks (m : Machine) (on : Bool) (id : Nat) (mem : BitVec 5 → BitVec 16) : BitVec 8 :=
  if m.Tries on then looksAt id m.s (m.s.word mem) else 0

/-- In a clock, a machine depends on no IRQ flag but the one of `Machine.looks`. -/
theorem clock_flags (c : Config) (id : Nat) (mem : BitVec 5 → BitVec 16) (on : Bool) (g : BitVec 32) {f f' : BitVec 8} (m : Machine)
    (h : f &&& m.looks on id mem = f' &&& m.looks on id mem) : m.clock c id mem on ⟨g, f⟩ = m.clock c id mem on ⟨g, f'⟩ := by
  unfold Machine.clock
  by_cases h1 : m.s.forced = true ∨ on = true ∧ m.count ≤ 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    unfold cycle
    by_cases h2 : m.s.Idle
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      unfold Machine.looks at h
      rw [ite_eq_left ⟨h1, h2⟩] at h
      rw [execute_flags c id g m.s _ h]
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- A machine of the chip and a machine of the RP2040, which are `on` or off, hold the same
registers (`Same`), and a refill that is due on the RP2040 is due on the chip. While they are on,
their dividers are at the same place: the RP2040 counts from the divisor down to 1, the chip from
the divisor minus 1 down to 0. -/
structure SameMachine (c : Config) (on : Bool) (s : SMState) (m : Machine) : Prop where
  regs : Same c s m.s
  due : Due c m.s → Due c (read s)
  count : on = true → m.count = s.divCount + 1 ∧ m.frac = 0

/-- One clock of the RP2040's divider, in the way in which the chip counts. The two are one apart,
and there is no fraction. -/
theorem divide_eq {c : Config} (hc : c.Fits) {m : Machine} {d : Nat} (h : m.count = d + 1 ∧ m.frac = 0) :
    (m.divide c).count = (if d = 0 then c.chip.div - 1 else d - 1) + 1 ∧ (m.divide c).frac = 0 := by
  have h0 : c.clkdivInt.toNat ≠ 0 := fun h => hc.1 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hd : c.chip.div = c.clkdivInt.toNat := by
    show (if c.clkdivInt = 0 then 1 else c.clkdivInt.toNat) = _
    rw [ite_eq_right hc.1]
  unfold Machine.divide
  rw [h.1, h.2, hd, hc.2.1]
  by_cases h1 : d = 0
  · subst h1
    rw [ite_eq_right (by omega), ite_eq_right hc.1, ite_eq_left rfl]
    exact ⟨by show c.clkdivInt.toNat + (0 + 0) / 256 = _; omega, rfl⟩
  · rw [ite_eq_left (by omega), ite_eq_right h1]
    exact ⟨by show d + 1 - 1 = _; omega, rfl⟩

/-- An execution cycle does not touch the divider, and puts nothing into the TX FIFO. -/
theorem tick_frame (cfg : SMConfig) (id : Nat) (env : SMEnv) (sh : Corollary.Shared) (s : SMState) :
    (Corollary.SM.tick cfg id env sh s).1.divCount = s.divCount ∧ (Corollary.SM.tick cfg id env sh s).1.tx.data.length ≤ s.tx.data.length := by
  have fill : ∀ s : SMState, (Corollary.autopullRefill cfg s).divCount = s.divCount ∧ (Corollary.autopullRefill cfg s).tx.data.length ≤ s.tx.data.length := by
    intro s
    unfold Corollary.autopullRefill
    split
    · exact ⟨rfl, by simp [Corollary.Fifo.drop]⟩
    · exact ⟨rfl, Nat.le_refl _⟩
  have op : ∀ (o : Corollary.Op) (s : SMState), (Corollary.execOp cfg id env sh s o).s.divCount = s.divCount ∧
      (Corollary.execOp cfg id env sh s o).s.tx.data.length ≤ s.tx.data.length := by
    intro o s
    cases o <;> simp only [Corollary.execOp]
    case jmp c a => cases c <;> exact ⟨rfl, Nat.le_refl _⟩
    case wait p q i =>
      cases q
      case irq => unfold Corollary.execWait; dsimp only; repeat' split
                  all_goals exact ⟨rfl, Nat.le_refl _⟩
      all_goals exact ⟨rfl, Nat.le_refl _⟩
    case in_ q n => unfold Corollary.execIn; dsimp only; repeat' split
                    all_goals exact ⟨rfl, Nat.le_refl _⟩
    case out d n => unfold Corollary.execOut; dsimp only; repeat' split
                    all_goals exact ⟨rfl, Nat.le_refl _⟩
    case push => unfold Corollary.execPush; repeat' split
                 all_goals exact ⟨rfl, Nat.le_refl _⟩
    case pull => unfold Corollary.execPull; repeat' split
                 all_goals exact ⟨rfl, by simp [Corollary.Fifo.drop]⟩
    case mov d o q => cases d <;> exact ⟨rfl, Nat.le_refl _⟩
    case irq => unfold Corollary.execIrq; dsimp only; repeat' split
                all_goals exact ⟨rfl, Nat.le_refl _⟩
    case set d v => cases d <;> exact ⟨rfl, Nat.le_refl _⟩
  have last : ∀ (d : Corollary.DsSplit) (s : SMState) (r : Corollary.ExecResult), (conclude cfg d s r).1.divCount = r.s.divCount ∧
      (conclude cfg d s r).1.tx = r.s.tx := by
    intro d s r
    unfold conclude
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  by_cases h : s.delay > 0 ∧ ¬ s.hostExec = true
  · unfold Corollary.SM.tick
    rw [ite_eq_left h]
    exact ⟨rfl, Nat.le_refl _⟩
  · obtain ⟨s0, h0, h1⟩ : ∃ s0 : SMState, (if (match (Corollary.decode (s.currentWord env)).op with | .pull .. => true | _ => false) = true then s
        else Corollary.autopullRefill cfg s) = s0 ∧ s0.divCount = s.divCount ∧ s0.tx.data.length ≤ s.tx.data.length := by
      refine ⟨_, rfl, ?_⟩
      split
      · exact ⟨rfl, Nat.le_refl _⟩
      · exact fill s
    rw [tick_attempt cfg id env sh h rfl h0]
    obtain ⟨l1, l2⟩ := last (Corollary.splitDs cfg (Corollary.decode (s.currentWord env)).ds) s0 (Corollary.execOp cfg id env sh s0 (Corollary.decode (s.currentWord env)).op)
    obtain ⟨o1, o2⟩ := op (Corollary.decode (s.currentWord env)).op s0
    rw [l1, l2]
    exact ⟨o1.trans h1.1, Nat.le_trans o2 h1.2⟩

/-- **One machine in one clock.** Machine `i` of the chip does what machine `i` of the RP2040
does. -/
theorem stepSM_eq {c : Config} (hc : c.Fits) {st : ChipState} {view : BitVec 32} {i : Nat} {mem : BitVec 5 → BitVec 16} {on : Bool}
    (hcfg : st.cfg i = c.chip) (hmem : st.imemFn = mem) (hon : st.enabled.getLsbD i = on) {m m' : Machine} {e : Effect}
    (hs : SameMachine c on (st.sm i) m) (h : m.clock c i mem on ⟨view, st.shared.irq⟩ = some (m', e))
    (clean : m.Tries on → Clean c m.s (m.s.word mem)) :
    ∃ s, st.stepSM view i = { st.setSM i s with shared := e.apply st.shared } ∧ SameMachine c on s m' ∧
      s.tx.data.length ≤ (st.sm i).tx.data.length := by
  have hf : (st.sm i).hostExec = m.s.forced := hs.regs.fields.2.2.1
  have hrun : ((st.sm i).hostExec || (on && decide ((st.sm i).divCount = 0))) = true ↔ m.s.forced = true ∨ on = true ∧ m.count ≤ 1 := by
    rw [hf]
    cases on
    · simp
    · have := (hs.count rfl).1
      simp [show m.count ≤ 1 ↔ (st.sm i).divCount = 0 by omega]
  have hdiv : ∀ u : SMState, u.divCount = (st.sm i).divCount → on = true →
      (m.divide c).count = (if on then (if u.divCount = 0 then c.chip.div - 1 else u.divCount - 1) else u.divCount) + 1 ∧
        (m.divide c).frac = 0 := by
    intro u hu h1
    rw [hu, h1]
    exact divide_eq hc (hs.count h1)
  let next (u : SMState) : SMState :=
    { u with divCount := if on then (if u.divCount = 0 then c.chip.div - 1 else u.divCount - 1) else u.divCount }
  unfold ChipState.stepSM
  dsimp only
  rw [hcfg, hmem, hon]
  unfold Machine.clock at h
  by_cases h1 : m.s.forced = true ∨ on = true ∧ m.count ≤ 1
  · rw [ite_eq_left h1] at h
    rw [ite_eq_left (hrun.mpr h1)]
    obtain ⟨⟨t', e'⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h
    rw [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨g1, g2⟩ := tick_eq hc i mem view st.shared hs.regs h2 fun hi => clean ⟨h1, hi⟩
    have g3 := tick_frame c.chip i ⟨view, mem⟩ st.shared (st.sm i)
    refine ⟨next (Corollary.SM.tick c.chip i ⟨view, mem⟩ st.shared (st.sm i)).1, ?_, ⟨g1, fun h => absurd h (not_due_cycle h2), fun h => hdiv _ g3.1 h⟩, g3.2⟩
    rw [g2]
  · rw [ite_eq_right h1, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_right (fun h => h1 (hrun.mp h))]
    have hm : (m.divide c).s = m.s := by unfold Machine.divide; split <;> rfl
    refine ⟨next (st.sm i), ?_, ⟨?_, ?_, fun h => hdiv (st.sm i) rfl h⟩, Nat.le_refl _⟩
    · rw [apply_nothing]
    · show Same c (st.sm i) (m.divide c).s
      rw [hm]; exact hs.regs
    · show Due c (m.divide c).s → Due c (read (st.sm i))
      rw [hm]; exact hs.due

/-! ## All machines in one clock -/

/-- The chip `st` and the block `b` hold the same: the configurations `c`, the program memory `mem`,
the machines that are `on`, the registers of every machine, and what the machines share. -/
structure Agree (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (st : ChipState) (b : Block) : Prop where
  size : st.sms.size = Corollary.numSM
  cfg : ∀ m : Fin 3, st.cfg m = (c m).chip
  imem : st.imemFn = mem
  enabled : ∀ m : Fin 3, st.enabled.getLsbD m = on m
  machine : ∀ m : Fin 3, SameMachine (c m) (on m) (st.sm m) (b.get m)
  shared : st.shared = ⟨b.out, b.dir, b.irq⟩

/-- The block of the RP2040 that holds what the chip `st` holds, with its dividers at the same
place. -/
def Block.ofChip (st : ChipState) : Block where
  m0 := { s := read (st.sm 0), count := (st.sm 0).divCount + 1 }
  m1 := { s := read (st.sm 1), count := (st.sm 1).divCount + 1 }
  m2 := { s := read (st.sm 2), count := (st.sm 2).divCount + 1 }
  out := st.shared.pinsOut
  dir := st.shared.pinsDir
  irq := st.shared.irq

/-- **Every state of the chip is that of a block.** So the comparison can start in any state whose
configurations exist on the RP2040. -/
theorem agree_ofChip {c : Fin 3 → Config} {st : ChipState} (h1 : st.sms.size = Corollary.numSM) (h2 : ∀ m : Fin 3, st.cfg m = (c m).chip) :
    Agree c st.imemFn (fun m => st.enabled.getLsbD m) st (.ofChip st) where
  size := h1
  cfg := h2
  imem := rfl
  enabled _ := rfl
  machine m := by
    match m with
    | 0 | 1 | 2 => exact ⟨rfl, fun h => h, fun _ => ⟨rfl, rfl⟩⟩
  shared := rfl

/-- What machine `m` does to the pins and flags in this clock. -/
def Block.effect (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (gpio : BitVec 32) (b : Block) (m : Fin 3) : Effect :=
  (((b.get m).clock (c m) m mem (on m) ⟨gpio, b.irq⟩).map (·.2)).getD {}

/-- What the comparison asks of the machines in one clock. `clean` is about each machine by itself
(`Pio.Clean`). `flags` says that no machine looks at a flag that a lower-numbered one changes in
this clock, or clears one that a lower-numbered one sets. That's because the machines of the RP2040
see the flags from before the clock and setting wins over clearing, while the machines of the chip
take their turns. -/
structure Block.Calm (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (gpio : BitVec 32) (b : Block) : Prop where
  clean : ∀ m, (b.get m).Tries (on m) → Clean (c m) (b.get m).s ((b.get m).s.word mem)
  flags : ∀ i j : Fin 3, i < j →
    ((b.effect c mem on gpio i).irqSet ||| (b.effect c mem on gpio i).irqClear) &&& (b.get j).looks (on j) j mem = 0 ∧
      (b.effect c mem on gpio i).irqSet &&& (b.effect c mem on gpio j).irqClear = 0

/-- A machine that looks at none of the flags that are set or cleared sees no difference. -/
theorem unseen {f s k l : BitVec 8} (h : (s ||| k) &&& l = 0) : (f &&& ~~~k ||| s) &&& l = f &&& l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] at this ⊢
  revert this
  cases f.getLsbD i <;> cases s.getLsbD i <;> cases k.getLsbD i <;> cases l.getLsbD i <;> decide

/-- Three writes to the flags, one after the other, do the same as one write, if none of them clears
a flag that an earlier one has set. -/
theorem merge_flags {f s0 k0 s1 k1 s2 k2 : BitVec 8} (h01 : s0 &&& k1 = 0) (h02 : s0 &&& k2 = 0) (h12 : s1 &&& k2 = 0) :
    ((f &&& ~~~k0 ||| s0) &&& ~~~k1 ||| s1) &&& ~~~k2 ||| s2 = f &&& ~~~(k0 ||| k1 ||| k2) ||| (s0 ||| s1 ||| s2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (·.getLsbD i) h01
  have h2 := congrArg (·.getLsbD i) h02
  have h3 := congrArg (·.getLsbD i) h12
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] at h1 h2 h3 ⊢
  revert h1 h2 h3
  cases f.getLsbD i <;> cases s0.getLsbD i <;> cases k0.getLsbD i <;> cases s1.getLsbD i <;> cases k1.getLsbD i <;>
    cases s2.getLsbD i <;> cases k2.getLsbD i <;> decide

/-- If machine `i` of a chip is replaced by `s`, then machine `i` is `s` and the others are as
before. -/
theorem sm_setSM {st : ChipState} {i : Nat} (hi : i < st.sms.size) (s : SMState) (j : Nat) :
    (st.setSM i s).sm j = if j = i then s else st.sm j := by
  unfold ChipState.sm ChipState.setSM
  by_cases h : j = i
  · subst h
    simp [Array.getD, hi]
  · rw [ite_eq_right h]
    simp only [Array.getD, Array.size_setIfInBounds]
    split
    · exact Array.getElem_setIfInBounds_ne _ (Ne.symm h)
    · rfl

/-- **All machines in one clock.** If the chip and the block hold the same and the clock is calm
(`Block.Calm`), they still hold the same after their three machines have done it. No TX FIFO of the
chip is longer than before. -/
theorem Agree.machines {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} (hc : ∀ m, (c m).Fits) {st : ChipState} {b b' : Block}
    (h : Agree c mem on st b) {gpio : BitVec 32} (hb : b.machines c mem on gpio = some b') (calm : b.Calm c mem on gpio) :
    Agree c mem on (((st.stepSM gpio 0).stepSM gpio 1).stepSM gpio 2) b' ∧
      ∀ m : Fin 3, (((((st.stepSM gpio 0).stepSM gpio 1).stepSM gpio 2)).sm m).tx.data.length ≤ (st.sm m).tx.data.length := by
  obtain ⟨hsize, hcfg, himem, hen, hm, hsh⟩ := h
  have h3 : st.sms.size = 3 := hsize
  unfold Block.machines at hb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists] at hb
  obtain ⟨m0, e0, q0, m1, e1, q1, m2, e2, q2, rfl⟩ := hb
  have f0 : b.effect c mem on gpio 0 = e0 := by
    show ((Machine.clock _ _ _ _ _ b.m0).map _).getD _ = _
    erw [q0]; rfl
  have f1 : b.effect c mem on gpio 1 = e1 := by
    show ((Machine.clock _ _ _ _ _ b.m1).map _).getD _ = _
    erw [q1]; rfl
  have f2 : b.effect c mem on gpio 2 = e2 := by
    show ((Machine.clock _ _ _ _ _ b.m2).map _).getD _ = _
    erw [q2]; rfl
  have g01 := calm.flags 0 1 (by decide)
  have g02 := calm.flags 0 2 (by decide)
  have g12 := calm.flags 1 2 (by decide)
  rw [f0, f1] at g01
  rw [f0, f2] at g02
  rw [f1, f2] at g12
  have hirq : st.shared.irq = b.irq := by rw [hsh]
  -- machine 0
  obtain ⟨s0, r0, n0, l0⟩ := stepSM_eq (hc 0) (view := gpio) (i := 0) (hcfg 0) himem (hen 0) (hm 0) (by rw [hirq]; exact q0) (calm.clean 0)
  -- machine 1
  have q1' : b.m1.clock (c 1) 1 mem (on 1) ⟨gpio, (e0.apply st.shared).irq⟩ = some (m1, e1) := by
    rw [← q1]
    refine clock_flags (c 1) 1 mem (on 1) gpio b.m1 ?_
    show (st.shared.irq &&& ~~~e0.irqClear ||| e0.irqSet) &&& _ = _
    rw [hirq]; exact unseen g01.1
  have k1 : (st.stepSM gpio 0).sm 1 = st.sm 1 := by
    rw [r0]; exact (sm_setSM (by omega) s0 1).trans (ite_eq_right (by decide))
  obtain ⟨s1, r1, n1, l1⟩ := stepSM_eq (hc 1) (st := st.stepSM gpio 0) (view := gpio) (i := 1) (mem := mem) (on := on 1) (m := b.m1)
    (by rw [r0]; exact hcfg 1) (by rw [r0]; exact himem) (by rw [r0]; exact hen 1) (by rw [k1]; exact hm 1) (by rw [r0]; exact q1') (calm.clean 1)
  -- machine 2
  have q2' : b.m2.clock (c 2) 2 mem (on 2) ⟨gpio, (e1.apply (e0.apply st.shared)).irq⟩ = some (m2, e2) := by
    rw [← q2]
    refine clock_flags (c 2) 2 mem (on 2) gpio b.m2 ?_
    show ((st.shared.irq &&& ~~~e0.irqClear ||| e0.irqSet) &&& ~~~e1.irqClear ||| e1.irqSet) &&& _ = _
    rw [hirq]; exact (unseen g12.1).trans (unseen g02.1)
  have k2 : ((st.stepSM gpio 0).stepSM gpio 1).sm 2 = st.sm 2 := by
    rw [r1]
    refine (sm_setSM (by rw [r0]; simp [ChipState.setSM, h3]) s1 2).trans ((ite_eq_right (by decide)).trans ?_)
    rw [r0]; exact (sm_setSM (by omega) s0 2).trans (ite_eq_right (by decide))
  obtain ⟨s2, r2, n2, l2⟩ := stepSM_eq (hc 2) (st := (st.stepSM gpio 0).stepSM gpio 1) (view := gpio) (i := 2) (mem := mem) (on := on 2) (m := b.m2)
    (by rw [r1, r0]; exact hcfg 2) (by rw [r1, r0]; exact himem) (by rw [r1, r0]; exact hen 2) (by rw [k2]; exact hm 2)
    (by rw [r1, r0]; exact q2') (calm.clean 2)
  rw [k1] at l1
  rw [k2] at l2
  have sm : ∀ m : Fin 3, (((st.stepSM gpio 0).stepSM gpio 1).stepSM gpio 2).sm m = match m with | 0 => s0 | 1 => s1 | 2 => s2 := by
    intro m
    have z1 : 1 < (st.stepSM gpio 0).sms.size := by rw [r0]; simp [ChipState.setSM, h3]
    have z2 : 2 < ((st.stepSM gpio 0).stepSM gpio 1).sms.size := by rw [r1, r0]; simp [ChipState.setSM, h3]
    rw [r2]
    refine (sm_setSM z2 s2 m).trans ?_
    match m with
    | 2 => rfl
    | 1 => rw [r1]; exact (sm_setSM z1 s1 1).trans rfl
    | 0 => rw [r1]; refine (sm_setSM z1 s1 0).trans ?_; rw [r0]; exact (sm_setSM (by omega) s0 0).trans rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [r2, r1, r0]; simp [ChipState.setSM, h3, Corollary.numSM]
  · intro m; rw [r2, r1, r0]; exact hcfg m
  · rw [r2, r1, r0]; exact himem
  · intro m; rw [r2, r1, r0]; exact hen m
  · intro m; rw [sm m]
    match m with
    | 0 => exact n0
    | 1 => exact n1
    | 2 => exact n2
  · rw [r2, r1, r0]
    show e2.apply (e1.apply (e0.apply st.shared)) = _
    rw [hsh]
    exact congrArg (Corollary.Shared.mk _ _) (merge_flags g01.2 g02.2 g12.2)
  · intro m; rw [sm m]
    match m with
    | 0 => exact l0
    | 1 => exact l1
    | 2 => exact l2

/-! ## The host -/

/-- The access to the register file of the chip that does what `Bus` says. -/
def Bus.op : Bus → HostOp
  | .push m w => .write (Corollary.Reg.txf m) w
  | .pop m => .read (Corollary.Reg.rxf m)
  | .force m w => .write (Corollary.Reg.smInstr m) (w.setWidth 32)
  | .clearIrq mask => .write Corollary.Reg.irq (mask.setWidth 32)
  | .forceIrq mask => .write Corollary.Reg.irqForce (mask.setWidth 32)

/-- If machine `m` of a block is replaced by `a`, then machine `m` is `a` and the others are as
before. -/
theorem get_put (b : Block) (m k : Fin 3) (a : Machine) : (b.put m a).get k = if k = m then a else b.get k := by
  match m, k with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl

/-- When another word comes, it doesn't matter for the next refill whether the refill before it has
been done yet. -/
theorem refill_push {c : Config} (t : State) (w : BitVec 32) :
    refill c { t with tx := t.tx ++ [w] } = refill c { refill c t with tx := (refill c t).tx ++ [w] } := by
  by_cases h : Due c t
  · have h' : Due c { t with tx := t.tx ++ [w] } := ⟨h.1, h.2.1, by simp⟩
    rw [refill_of_due h, refill_of_due h', refill_of_not_due]
    · cases ht : t.tx with
      | nil => exact absurd ht h.2.2
      | cons a l => simp [State.fill]
    · intro h2
      have := bits_pos c.pullThresh
      have := h2.2.1
      simp only [State.fill] at this
      omega
  · rw [refill_of_not_due h]

/-- The chip never has more than one word that the RP2040 does not have. -/
theorem SameMachine.tx {c : Config} {on : Bool} {s : SMState} {m : Machine} (h : SameMachine c on s m) :
    m.s.tx.length ≤ s.tx.data.length ∧ s.tx.data.length ≤ m.s.tx.length + 1 := by
  have hs : refill c (read s) = refill c m.s := h.regs
  have h8 : (read s).tx.length = s.tx.data.length := rfl
  by_cases h1 : Due c m.s
  · have h2 := h.due h1
    rw [refill_of_due h1, refill_of_due h2] at hs
    have h3 := congrArg (fun t => t.tx.length) hs
    have h6 := List.length_pos_iff.mpr h1.2.2
    have h7 := List.length_pos_iff.mpr h2.2.2
    simp only [State.fill, List.length_tail] at h3
    omega
  · rw [refill_of_not_due h1] at hs
    have h3 := congrArg (fun t => t.tx.length) hs
    by_cases h2 : Due c (read s)
    · rw [refill_of_due h2] at h3
      have h7 := List.length_pos_iff.mpr h2.2.2
      simp only [State.fill, List.length_tail] at h3
      omega
    · rw [refill_of_not_due h2] at h3
      omega

section

variable {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} {st : ChipState} {b : Block}

/-- The chip and the block still hold the same after machine `m` of each has got a new state, if the
two new states are the same. -/
theorem Agree.put (h : Agree c mem on st b) (m : Fin 3) {s : SMState} {a : State} (hs : Same (c m) s a) (hd : Due (c m) a → Due (c m) (read s))
    (hn : s.divCount = (st.sm m).divCount) : Agree c mem on (st.setSM m s) (b.put m { b.get m with s := a }) := by
  obtain ⟨hsize, hcfg, himem, hen, hm, hsh⟩ := h
  have h3 : (m : Nat) < st.sms.size := by have := m.isLt; rw [hsize]; exact this
  refine ⟨by simp [ChipState.setSM, hsize], hcfg, himem, hen, fun k => ?_, ?_⟩
  · rw [get_put, sm_setSM h3]
    by_cases hk : k = m
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨hs, hd, fun ho => by rw [hn]; exact (hm k).count ho⟩
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk (Fin.ext h))]
      exact hm k
  · refine Eq.trans ?_ (hsh.trans ?_)
    · rfl
    · match m with
      | 0 | 1 | 2 => rfl

/-- The chip and the block still hold the same after the same change `g` of machine `m` in both, if
`g` leaves the registers of a refill alone. -/
theorem Agree.map (h : Agree c mem on st b) (m : Fin 3) (g : State → State) (hg : ∀ t a b l, g (t.fill a b l) = (g t).fill a b l)
    (h1 : ∀ t, (g t).osrCount = t.osrCount) (h2 : ∀ t, (g t).tx = t.tx) {s : SMState} (hs : read s = g (read (st.sm m)))
    (hn : s.divCount = (st.sm m).divCount) : Agree c mem on (st.setSM m s) (b.put m { b.get m with s := g (b.get m).s }) := by
  refine h.put m ?_ ?_ hn
  · show refill _ _ = refill _ _
    rw [hs, refill_comm g hg h1 h2, refill_comm g hg h1 h2, show refill (c m) (read (st.sm m)) = refill (c m) (b.get m).s from (h.machine m).regs]
  · intro hd
    have := (h.machine m).due (by unfold Due at hd ⊢; rw [h1, h2] at hd; exact hd)
    rw [hs]
    unfold Due at this ⊢
    rw [h1, h2]; exact this

/-- A read of an RX FIFO takes its first word out. If there is none, it sets the underrun flag. -/
theorem hostRead_rxf (st : ChipState) (m : Fin 3) : (st.hostRead (Corollary.Reg.rxf m)).2 =
    if (st.sm m).rx.isEmpty then st.setSM m { st.sm m with rxUnder := true } else st.setSM m { st.sm m with rx := (st.sm m).rx.drop } := by
  match m with
  | 0 | 1 | 2 =>
    simp only [ChipState.hostRead, Corollary.Reg.rxf, Corollary.Reg.ctrl, Corollary.Reg.fstat, Corollary.Reg.fdebug, Corollary.Reg.flevel, Corollary.Reg.irq,
      Corollary.Reg.gpioIn, Corollary.Reg.gpioOut, Corollary.Reg.gpioOe, Corollary.Reg.gpioOeInv, Corollary.Reg.gpioOutInv, Corollary.Reg.gpioInInv, Corollary.Reg.id,
      Corollary.Reg.version]
    simp
    split <;> rfl

/-- After the host has read an RX FIFO, the chip and the block still hold the same. -/
theorem Agree.served (h : Agree c mem on st b) (m : Fin 3) : Agree c mem on (st.hostRead (Corollary.Reg.rxf m)).2 (b.pop m) := by
  rw [hostRead_rxf]
  have go := fun (s : SMState) hs => h.map m (fun t => { t with rx := t.rx.tail }) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (s := s) hs
  by_cases he : (st.sm m).rx.isEmpty = true
  · rw [ite_eq_left he]
    refine go _ ?_ rfl
    have : (st.sm m).rx.data = [] := by simpa [Corollary.Fifo.isEmpty] using he
    show ({ read (st.sm m) with rx := (st.sm m).rx.data } : State) = { read (st.sm m) with rx := (st.sm m).rx.data.tail }
    rw [this]; rfl
  · rw [ite_eq_right he]
    exact go _ rfl rfl

/-- A write to the instruction register of a machine leaves the instruction there for the machine,
which executes it next. -/
theorem write_instr (st : ChipState) (m : Fin 3) (w : BitVec 16) : st.hostWrite (Corollary.Reg.smInstr m) (w.setWidth 32) =
    st.setSM m { st.sm m with execPending := some w, hostExec := true } := by
  have hw : (w.setWidth 32).extractLsb' 0 16 = w := by rw [extract_zero, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  match m with
  | 0 | 1 | 2 =>
    simp only [ChipState.hostWrite, Corollary.Reg.smInstr, Corollary.Reg.smBase, Corollary.Reg.ctrl, Corollary.Reg.fdebug, Corollary.Reg.irq, Corollary.Reg.irqForce,
      Corollary.Reg.gpioOeInv, Corollary.Reg.gpioOutInv, Corollary.Reg.gpioInInv, ChipState.smOfAddr, hw]
    simp

/-- A write to a register. Under autopull the TX FIFO of the chip can hold one word more than that
of the RP2040, and `room` says that it takes the word. -/
theorem Agree.write (hc : ∀ m, (c m).Fits) (h : Agree c mem on st b) (a : Bus) {b' : Block} (hb : b.write c a = some b')
    (room : ∀ m w, a = .push m w → (c m).autopull = true → (st.sm m).tx.isFull = false) :
    Agree c mem on (match a.op with | .write r v => st.hostWrite r v | .read _ => st) b' := by
  have byte : ∀ mask : BitVec 8, (mask.setWidth 32).extractLsb' 0 8 = mask := fun mask => by
    rw [extract_zero, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  cases a with
  | pop m =>
      rw [Block.write, Option.some.injEq] at hb
      subst hb; exact h
  | clearIrq mask =>
      rw [Block.write, Option.some.injEq] at hb
      subst hb
      refine ⟨h.size, h.cfg, h.imem, h.enabled, h.machine, ?_⟩
      show ({ st.shared with irq := st.shared.irq &&& ~~~((mask.setWidth 32).extractLsb' 0 8) } : Corollary.Shared) = _
      rw [byte, h.shared]
  | forceIrq mask =>
      rw [Block.write, Option.some.injEq] at hb
      subst hb
      refine ⟨h.size, h.cfg, h.imem, h.enabled, h.machine, ?_⟩
      show ({ st.shared with irq := st.shared.irq ||| (mask.setWidth 32).extractLsb' 0 8 } : Corollary.Shared) = _
      rw [byte, h.shared]
  | force m w =>
      rw [Block.write] at hb
      split at hb
      · rw [Option.some.injEq] at hb
        subst hb
        show Agree c mem on (st.hostWrite (Corollary.Reg.smInstr m) (w.setWidth 32)) _
        rw [write_instr]
        exact h.map m (fun t => { t with latch := some w, forced := true }) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl
      · exact absurd hb (by simp)
  | push m w =>
      rw [Block.write, Option.some.injEq] at hb
      show Agree c mem on (Corollary.Proofs.push st m w) b'
      rw [Corollary.Lanes.push_eq]
      have hs : refill (c m) (read (st.sm m)) = refill (c m) (b.get m).s := (h.machine m).regs
      have hd := (h.machine m).due
      have full := full_iff (st.sm m).tx
      have depth : (c m).txDepth = 4 := txDepth_eq (hc m)
      rw [depth] at hb
      have less := (h.machine m).tx.1
      by_cases hf : (st.sm m).tx.isFull = true
      · -- a full FIFO, with autopull off
        have ha : (c m).autopull = false := by
          cases ha : (c m).autopull
          · rfl
          · exact absurd hf (by rw [room m w rfl ha]; exact Bool.false_ne_true)
        have e : read (st.sm m) = (b.get m).s := (same_iff ha _ _).mp (h.machine m).regs
        have e' : (b.get m).s.tx = (st.sm m).tx.data := by rw [← e]; rfl
        rw [ite_eq_right (by rw [e']; exact full.mp hf)] at hb
        rw [ite_eq_left hf]
        subst hb
        have := h.put m (s := { st.sm m with txOver := true }) (a := (b.get m).s) (h.machine m).regs hd rfl
        have same : b.put m { b.get m with s := (b.get m).s } = b := by
          match m with
          | 0 | 1 | 2 => rfl
        rw [same] at this
        exact this
      · have h4 : (st.sm m).tx.data.length < 4 := Decidable.byContradiction fun h' => hf (full.mpr h')
        rw [ite_eq_left (Nat.lt_of_le_of_lt less h4)] at hb
        rw [ite_eq_right hf]
        subst hb
        refine h.put m ?_ ?_ rfl
        · show refill (c m) { read (st.sm m) with tx := (read (st.sm m)).tx ++ [w] } = refill _ _
          rw [refill_push, hs, ← refill_push]
        · intro h1
          have h2 : (c m).autopull = true ∧ bits (c m).pullThresh ≤ (read (st.sm m)).osrCount := by
            by_cases h3 : Due (c m) (b.get m).s
            · exact ⟨(hd h3).1, (hd h3).2.1⟩
            · rw [refill_of_not_due h3] at hs
              by_cases h4 : Due (c m) (read (st.sm m))
              · exact ⟨h4.1, h4.2.1⟩
              · rw [refill_of_not_due h4] at hs
                rw [hs]; exact ⟨h1.1, h1.2.1⟩
          exact ⟨h2.1, h2.2, by simp [read, Corollary.Fifo.push]⟩

end

/-! ## Any number of clocks -/

/-- **One clock.** If the chip and the block hold the same and the clock is calm (`Block.Calm`),
they still hold the same after it, with any levels at the pads and any access of the host. `room` is
about a word that the host writes for a machine with autopull: there's a place for it in the TX FIFO
of the chip. -/
theorem Agree.clock {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} (hc : ∀ m, (c m).Fits) {st : ChipState} {b b' : Block}
    (h : Agree c mem on st b) (pads : BitVec 20) (bus : Option Bus) (hb : b.clock c mem on st.pinsView bus = some b')
    (calm : (b.served bus).Calm c mem on st.pinsView)
    (room : ∀ m w, bus = some (.push m w) → (c m).autopull = true → (st.sm m).tx.isFull = false) :
    Agree c mem on (st.step pads (bus.map Bus.op)).1 b' := by
  obtain ⟨b1, hb1, hb2⟩ := Option.bind_eq_some_iff.mp hb
  -- the synchronizer
  have sync : ∀ {s : ChipState} {b : Block} (x y : BitVec 20), Agree c mem on s b → Agree c mem on { s with sync2 := x, sync1 := y } b :=
    fun x y h => ⟨h.size, h.cfg, h.imem, h.enabled, h.machine, h.shared⟩
  -- the clock after a read
  have quiet : ∀ {s : ChipState}, s.pinsView = st.pinsView → Agree c mem on s (b.served bus) → Agree c mem on (s.step pads none).1 b1 := by
    intro s hv hs
    rw [Corollary.Lanes.step_eq_clocks _ _ _ (by simp)]
    dsimp only
    rw [hv]
    exact sync _ _ (hs.machines hc hb1 calm).1
  cases bus with
  | none =>
      rw [Option.some.injEq] at hb2
      subst hb2
      exact quiet rfl h
  | some a =>
      cases a with
      | pop m =>
          obtain rfl : b1 = b' := Option.some.inj hb2
          exact quiet (s := (st.hostRead (Corollary.Reg.rxf m)).2) (by rw [hostRead_rxf]; split <;> rfl) (h.served m)
      | push m w =>
          obtain ⟨h1, h2⟩ := h.machines hc hb1 calm
          show Agree c mem on (st.step pads (some (.write (Corollary.Reg.txf m) w))).1 b'
          rw [Corollary.Lanes.step_eq_clocks _ _ _ (by simp)]
          refine sync _ _ (h1.write hc (.push m w) hb2 fun k v he ha => ?_)
          obtain ⟨rfl, rfl⟩ := Bus.push.inj he
          have := room _ _ rfl ha
          have h3 := h2 m
          have f1 := full_iff (st.sm m).tx
          have f2 := full_iff ((((st.stepSM st.pinsView 0).stepSM st.pinsView 1).stepSM st.pinsView 2).sm m).tx
          rw [Bool.eq_false_iff] at this ⊢
          intro h4
          exact this (f1.mpr (by have := f2.mp h4; omega))
      | force m w =>
          show Agree c mem on (st.step pads (some (.write (Corollary.Reg.smInstr m) (w.setWidth 32)))).1 b'
          rw [Corollary.Lanes.step_eq_clocks _ _ _ (by simp)]
          exact sync _ _ ((h.machines hc hb1 calm).1.write hc (.force m w) hb2 fun _ _ he => absurd he (by simp))
      | clearIrq mask =>
          show Agree c mem on (st.step pads (some (.write Corollary.Reg.irq (mask.setWidth 32)))).1 b'
          rw [Corollary.Lanes.step_eq_clocks _ _ _ (by simp)]
          exact sync _ _ ((h.machines hc hb1 calm).1.write hc (.clearIrq mask) hb2 fun _ _ he => absurd he (by simp))
      | forceIrq mask =>
          show Agree c mem on (st.step pads (some (.write Corollary.Reg.irqForce (mask.setWidth 32)))).1 b'
          rw [Corollary.Lanes.step_eq_clocks _ _ _ (by simp)]
          exact sync _ _ ((h.machines hc hb1 calm).1.write hc (.forceIrq mask) hb2 fun _ _ he => absurd he (by simp))

/-- The chip after `n` clocks from `st`, with the levels `pads t` at its pads and the access `bus t`
in clock `t`. -/
def run (st : ChipState) (pads : Nat → BitVec 20) (bus : Nat → Option Bus) : Nat → ChipState
  | 0 => st
  | n + 1 => ((run st pads bus n).step (pads n) ((bus n).map Bus.op)).1

/-- **Every program.** A chip and a PIO block of the RP2040 that hold the same (`Agree`) run for `n`
clocks, for all contents `mem` of the program memory, all configurations `c` that fit, all levels at
the pads and all accesses of the host. The block gets the levels that the programs of the chip see.
When the datasheet says what the block does (`hb`), both hold the same again: registers, FIFOs,
pins, directions and flags.

`calm` and `room` are asked of every clock before. `every_manual` has neither. -/
theorem every {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} (hc : ∀ m, (c m).Fits) {st : ChipState} {b : Block}
    (h : Agree c mem on st b) (pads : Nat → BitVec 20) (bus : Nat → Option Bus) : ∀ (n : Nat) {b' : Block},
    b.run c mem on (fun t => (run st pads bus t).pinsView) bus n = some b' →
    (∀ t, t < n → ∀ a, b.run c mem on (fun t => (run st pads bus t).pinsView) bus t = some a →
      (a.served (bus t)).Calm c mem on (run st pads bus t).pinsView) →
    (∀ t, t < n → ∀ m w, bus t = some (.push m w) → (c m).autopull = true → ((run st pads bus t).sm m).tx.isFull = false) →
    Agree c mem on (run st pads bus n) b'
  | 0, b', hb, _, _ => by
      rw [Block.run, Option.some.injEq] at hb
      subst hb; exact h
  | n + 1, b', hb, calm, room => by
      obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp hb
      have ih := every hc h pads bus n ha (fun t ht => calm t (by omega)) (fun t ht => room t (by omega))
      exact ih.clock hc (pads n) (bus n) hb (calm n (by omega) a ha) (room n (by omega))

/-! ## The conditions as a check -/

/-- Whether a clock is calm can be decided. -/
instance (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (gpio : BitVec 32) (b : Block) : Decidable (b.Calm c mem on gpio) :=
  decidable_of_iff ((∀ m, (b.get m).Tries (on m) → Clean (c m) (b.get m).s ((b.get m).s.word mem)) ∧ ∀ i j : Fin 3, i < j →
      ((b.effect c mem on gpio i).irqSet ||| (b.effect c mem on gpio i).irqClear) &&& (b.get j).looks (on j) j mem = 0 ∧
        (b.effect c mem on gpio i).irqSet &&& (b.effect c mem on gpio j).irqClear = 0)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.clean, h.flags⟩⟩

/-- The host leaves a place free in the TX FIFO of a machine with autopull. -/
def Bus.leavesRoom (c : Fin 3 → Config) (b : Block) : Option Bus → Bool
  | some (.push m _) => !(c m).autopull || decide ((b.get m).s.tx.length < 3)
  | _ => true

/-- `Block.clock` where the clock is calm and the host leaves room, and `none` elsewhere. These
conditions are about the RP2040 alone, so a run of its model checks them. -/
def calmClock (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (gpio : BitVec 32) (bus : Option Bus) (b : Block) : Option Block :=
  if (b.served bus).Calm c mem on gpio ∧ Bus.leavesRoom c b bus = true then b.clock c mem on gpio bus else none

/-- If the chip and the block hold the same and a clock passes the check of `calmClock`, they still
hold the same after it. -/
theorem Agree.calmClock {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} (hc : ∀ m, (c m).Fits) {st : ChipState} {b b' : Block}
    (h : Agree c mem on st b) (pads : BitVec 20) (bus : Option Bus) (hb : calmClock c mem on st.pinsView bus b = some b') :
    Agree c mem on (st.step pads (bus.map Bus.op)).1 b' := by
  unfold Pio.calmClock at hb
  split at hb
  · rename_i hq
    refine h.clock hc pads bus hb hq.1 fun m w he hp => ?_
    have h1 := hq.2
    rw [he] at h1
    simp only [Bus.leavesRoom, hp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    have h2 := (h.machine m).tx.2
    rw [Bool.eq_false_iff]
    intro h3
    have := (full_iff _).mp h3
    omega
  · exact absurd hb (by simp)

/-! ## Autopull at once

When a word reaches an exhausted OSR, the RP2040 fills it at the end of the next cycle, and an `OUT`
can shift one cycle later. The chip fills and shifts in one cycle. So the chip is a block of the
RP2040 whose autopull doesn't wait for the end of a cycle, `promptClock`. In such a block no refill
is due when an instruction starts, and only the other conditions of `calmClock` are left. -/

/-- The block with every OSR filled that autopull has to fill and has a word for. -/
def Block.filled (c : Fin 3 → Config) (b : Block) : Block :=
  { b with
    m0 := { b.m0 with s := refill (c 0) b.m0.s }
    m1 := { b.m1 with s := refill (c 1) b.m1.s }
    m2 := { b.m2 with s := refill (c 2) b.m2.s } }

/-- In `b.filled c`, machine `m` is that of `b` after a refill. -/
theorem Block.get_filled (c : Fin 3 → Config) (b : Block) (m : Fin 3) :
    (b.filled c).get m = { b.get m with s := refill (c m) (b.get m).s } := by
  match m with
  | 0 | 1 | 2 => rfl

/-- A chip that holds the same as a block also holds the same as the filled one. -/
theorem Agree.filled {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} {st : ChipState} {b : Block} (h : Agree c mem on st b) :
    Agree c mem on st (b.filled c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, fun m => ?_, h6⟩
  rw [Block.get_filled]
  obtain ⟨g1, -, g3⟩ := h5 m
  exact ⟨(show refill (c m) (read (st.sm m)) = refill (c m) (b.get m).s from g1).trans (refill_refill _).symm,
    fun h => absurd h (not_due_refill _), g3⟩

/-- `calmClock` for a block whose autopull does not wait for the end of a cycle: an exhausted OSR
with a word waiting for it is filled before the clock. -/
def promptClock (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (gpio : BitVec 32) (bus : Option Bus) (b : Block) :
    Option Block := calmClock c mem on gpio bus (b.filled c)

/-- If a clock passes `promptClock`, the chip and the block still hold the same after it. -/
theorem Agree.promptClock {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool} (hc : ∀ m, (c m).Fits) {st : ChipState} {b b' : Block}
    (h : Agree c mem on st b) (pads : BitVec 20) (bus : Option Bus) (hb : promptClock c mem on st.pinsView bus b = some b') :
    Agree c mem on (st.step pads (bus.map Bus.op)).1 b' :=
  h.filled.calmClock hc pads bus hb

end Pio
