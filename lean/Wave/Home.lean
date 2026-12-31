import Wave.Follow

/-!
# Between frames

When a frame is over, the program waits at its `pull` for the next word. The chip isn't quite as it
was before the first frame then: a counter has run out, or a pin still has the last bit. So the next
frame starts in another state, which the evaluation of the first frame doesn't cover. The way out is
to leave those bits free as well. `Home` is the family of machines that are like the loaded one
except for some groups of register bits, where the bits of a group change together. `homeL`
(`Wave.Again`) has the whole family in its lanes, and `homeOK` checks that a run ends in it.

`Waits` collects what makes a machine wait at home: it's alone, stands at a `pull`, and stays in the
family as long as no word comes (`Home.rest`).
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs

/-! ## The family -/

/-- Machine `m` of the member of the family with the bits `β`. -/
def homeS (F : ChipState) (m : Fin 3) (G : List (List Nat)) (P : Nat) (β : Nat → Bool) : SMState :=
  { F.sm m with x := wordOf β 32 (homeLevel G P (F.sm m) F.shared 0), y := wordOf β 32 (homeLevel G P (F.sm m) F.shared 1)
                isr := wordOf β 32 (homeLevel G P (F.sm m) F.shared 2), crc := wordOf β 32 (homeLevel G P (F.sm m) F.shared 3) }

/-- The shared state of the member of the family with the bits `β`. -/
def homeP (F : ChipState) (m : Fin 3) (G : List (List Nat)) (P : Nat) (β : Nat → Bool) : Shared :=
  { F.shared with pinsOut := wordOf β 32 (homeLevel G P (F.sm m) F.shared 4), pinsDir := wordOf β 32 (homeLevel G P (F.sm m) F.shared 5) }

/-- `t` is the machine `s` but for what does not matter to a machine that waits for a word: the OSR,
the FIFOs, the clock divider and the debug flags. -/
def Similar (t s : SMState) : Prop :=
  t = { s with osr := t.osr, osrCnt := t.osrCnt, tx := t.tx, rx := t.rx, divCount := t.divCount, stalled := t.stalled, txOver := t.txOver
               rxUnder := t.rxUnder, rxStall := t.rxStall, txStall := t.txStall }

/-- The machine `s` with the shared state `sh` is in the family: it's like machine `m` of `F` but
for the register bits in the groups `G`, and for what doesn't matter while it waits for a word
(`Similar`). -/
def Home (F : ChipState) (m : Fin 3) (G : List (List Nat)) (P : Nat) (s : SMState) (sh : Shared) : Prop :=
  ∃ β : Nat → Bool, Similar s (homeS F m G P β) ∧ sh = homeP F m G P β

/-- The registers of the family need only the bits of `β` below `P + G.length`. -/
theorem homeLevel_below (G : List (List Nat)) (P : Nat) (s : SMState) (sh : Shared) (k i : Nat) : (homeLevel G P s sh k i).below (P + G.length) = true := by
  unfold homeLevel
  split
  · rename_i j hj
    obtain ⟨h, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    simp only [Level.below, decide_eq_true_eq]; omega
  · rfl

/-- The registers of the family depend only on the bits of `β` from `P` on. -/
theorem homeLevel_congr {G : List (List Nat)} {P : Nat} {s : SMState} {sh : Shared} {β β' : Nat → Bool}
    (h : ∀ j, j < G.length → β' (P + j) = β (P + j)) (k i : Nat) : (homeLevel G P s sh k i).at β' = (homeLevel G P s sh k i).at β := by
  unfold homeLevel
  split
  · rename_i j hj
    obtain ⟨h1, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    simp only [Level.at, h j h1]
  · rfl

/-- The machine and the shared state of a member of the family depend only on the bits from `P` on,
one for each group. -/
theorem home_congr {F : ChipState} {m : Fin 3} {G : List (List Nat)} {P : Nat} {β β' : Nat → Bool} (h : ∀ j, j < G.length → β' (P + j) = β (P + j)) :
    homeS F m G P β' = homeS F m G P β ∧ homeP F m G P β' = homeP F m G P β := by
  have e : ∀ k, wordOf β' 32 (homeLevel G P (F.sm m) F.shared k) = wordOf β 32 (homeLevel G P (F.sm m) F.shared k) := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_wordOf _ _ hi, getLsbD_wordOf _ _ hi, homeLevel_congr h]
  simp only [homeS, homeP, e, and_self]

/-! ## The family in lanes -/

/-- The mix of a chip whose machine `m`, pins and synchronizer have been replaced. -/
theorem put_mix (F : ChipState) (S : List Nat) (c : Chip) (m : Fin 3) (M : Mach) (p : Pins) (t1 t2 : Nat) :
    ({ c.put m M p with sync1 := t1, sync2 := t2 } : Chip).mix F S = like (c.mix F S) m (M.mix S) (p.mix S) (mix 20 S t1) (mix 20 S t2) := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  match m with
  | 0 | 1 | 2 => rfl

/-- Every mix of the lanes of `homeL` is a member of the family: the machine with the free bits `β`,
and with the levels in the synchronizer that `β` has for them. -/
theorem homeL_mix {F : ChipState} {m : Fin 3} {G : List (List Nat)} {P K : Nat} (hF : F.sms.size = numSM) (hK : P + G.length + 40 ≤ K) (β : Nat → Bool) :
    (homeL (ones (K + 1)) F m G P).mix F (lanes β K) = like F m (homeS F m G P β) (homeP F m G P β)
      (wordOf β 20 fun i => .bit (P + G.length + i) false) (wordOf β 20 fun i => .bit (P + G.length + 20 + i) false) := by
  have hS := lanes_odd β K
  have e0 := mix_of hS hF
  have e1 : ((Chip.of (ones (K + 1)) F).mach m).mix (lanes β K) = F.sm m := by rw [← mach_mix F, e0]
  have e2 : (Chip.of (ones (K + 1)) F).sh.mix (lanes β K) = F.shared := congrArg ChipState.shared e0
  have r : ∀ k, mix 32 (lanes β K) (spread (ones (K + 1)) 32 (homeLevel G P (F.sm m) F.shared k)) = wordOf β 32 (homeLevel G P (F.sm m) F.shared k) :=
    fun k => mix_spread β (by decide) fun i _ => Level.below_mono (by omega) (homeLevel_below G P _ _ k i)
  rw [homeL, put_mix, e0, mix_spread β (by decide) fun i hi => by simp only [Level.below, decide_eq_true_eq]; omega,
    mix_spread β (by decide) fun i hi => by simp only [Level.below, decide_eq_true_eq]; omega]
  congr 1
  · show ({ ((Chip.of (ones (K + 1)) F).mach m).mix (lanes β K) with
      x := mix 32 (lanes β K) _, y := mix 32 (lanes β K) _, isr := mix 32 (lanes β K) _, crc := mix 32 (lanes β K) _ } : SMState) = _
    rw [e1, r, r, r, r]; rfl
  · show ({ (Chip.of (ones (K + 1)) F).sh.mix (lanes β K) with pinsOut := mix 32 (lanes β K) _, pinsDir := mix 32 (lanes β K) _ } : Shared) = _
    rw [e2, r, r]; rfl

/-- What `homeOK` says: every mix of the lanes is in the family, at the same phase of the clock
divider. -/
theorem homeOK_home {n : Nat} {S : List Nat} (hS : Odd n S) {F : ChipState} {m : Fin 3} {G : List (List Nat)} {c : Chip}
    (h : homeOK (ones n) F m G c = true) (P : Nat) : Home F m G P ((c.mach m).mix S) (c.sh.mix S) ∧ (c.mach m).divCount = (F.sm m).divCount := by
  simp only [homeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := h
  have reg : ∀ k, regAt ((c.mach m).mix S) (c.sh.mix S) k = mix 32 S (regL (c.mach m) c.sh k) := fun k => by
    match k with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _ + 5 => rfl
  have flagOf : ∀ q, bitAt ((c.mach m).mix S) (c.sh.mix S) q = parity S (fun a => flag (regL (c.mach m) c.sh (q / 32) >>> (q % 32)) a) := fun q => by
    rw [bitAt, reg, getLsbD_mix, decide_eq_true (Nat.mod_lt q (by decide)), Bool.true_and]
    congr 1; funext a
    rw [flag, Nat.testBit_shiftRight, Nat.add_comm]
  let β : Nat → Bool := fun i =>
    let r := (G.getD (i - P) []).headD 0
    bitAt ((c.mach m).mix S) (c.sh.mix S) r ^^ bitAt (F.sm m) F.shared r
  have key : ∀ k, k < 6 → wordOf β 32 (homeLevel G P (F.sm m) F.shared k) = mix 32 S (regL (c.mach m) c.sh k) := fun k hk => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h10 := List.all_eq_true.mp (List.all_eq_true.mp h9 k (List.mem_range.mpr hk)) i (List.mem_range.mpr hi)
    have e : (mix 32 S (regL (c.mach m) c.sh k)).getLsbD i = bitAt ((c.mach m).mix S) (c.sh.mix S) (32 * k + i) := by
      rw [bitAt, reg, show (32 * k + i) / 32 = k by omega, show (32 * k + i) % 32 = i by omega]
    rw [getLsbD_wordOf _ _ hi, e, homeLevel]
    split at h10
    · rename_i hj
      rw [hj]
      simp only [Level.at]
      rw [flagOf]
      exact (parity_const hS fun a ha => sameFlag_spec (of_decide_eq_true h10) a ha).symm
    · rename_i j hj
      rw [hj]
      simp only [Level.at, β, show P + j - P = j by omega]
      have h11 : (parity S (fun a => flag (regL (c.mach m) c.sh ((32 * k + i) / 32) >>> ((32 * k + i) % 32)) a) ^^
          parity S (fun a => flag (regL (c.mach m) c.sh ((G.getD j []).headD 0 / 32) >>> ((G.getD j []).headD 0 % 32)) a)) =
          (bitAt (F.sm m) F.shared (32 * k + i) ^^ bitAt (F.sm m) F.shared ((G.getD j []).headD 0)) := by
        rw [← parity_xor]
        refine parity_const hS fun a ha => ?_
        have := sameFlag_spec (of_decide_eq_true h10) a ha
        rwa [flag, Nat.testBit_xor] at this
      rw [← flagOf, ← flagOf] at h11
      revert h11
      cases bitAt ((c.mach m).mix S) (c.sh.mix S) (32 * k + i) <;> cases bitAt ((c.mach m).mix S) (c.sh.mix S) ((G.getD j []).headD 0) <;>
        cases bitAt (F.sm m) F.shared (32 * k + i) <;> cases bitAt (F.sm m) F.shared ((G.getD j []).headD 0) <;> decide
  refine ⟨⟨β, ?_, ?_⟩, h7⟩
  · simp only [Similar, homeS, key 0 (by decide), key 1 (by decide), key 2 (by decide), key 3 (by decide), regL, Mach.mix, h1, h2, h3, h4, h5, h6]
  · simp only [homeP, key 4 (by decide), key 5 (by decide), regL, Pins.mix, h8]

/-! ## Waiting -/

/-- If `isPull` says yes, the instruction is a `pull` that waits for a word, and without `ifempty`. -/
theorem isPull_spec {op : Op} (h : isPull op = true) : ∃ r, op = .pull false true r := by
  match op, h with
  | .pull false true r, _ => exact ⟨r, rfl⟩

/-- Machine `m` of the chip `F` is alone, all that its program does is `plain`, no instruction of
the host is waiting, and its FIFOs are empty. -/
structure Listens (F : ChipState) (m : Fin 3) : Prop where
  solo : Solo F m
  autopull : (F.cfg m).shift.autopull = false
  plain : ∀ p, plain (decode (F.imemFn p)).op = true
  pending : (F.sm m).execPending = none
  host : (F.sm m).hostExec = false
  tx : (F.sm m).tx.data = []
  rx : (F.sm m).rx.data = []

/-- If the check `listens` passes, the machine `Listens`. -/
theorem listens_spec {F : ChipState} {m : Fin 3} (h : listens F m = true) : Listens F m := by
  simp only [listens, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b⟩, c⟩ := h
  refine ⟨⟨a1, a2, fun i hi => ?_⟩, a3, fun p => ?_, a4, a5, a6, a7⟩
  · have := List.all_eq_true.mp b i (List.mem_finRange i)
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact this.resolve_left hi
  · have := List.all_eq_true.mp c p.toNat (List.mem_range.mpr p.isLt)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- A machine that `Listens` stands at a `pull`, in a clock in which it executes, and the `pull`
changes no pin on the way, for any member of the family (`side`). -/
structure Waits (F : ChipState) (m : Fin 3) (G : List (List Nat)) (P : Nat) : Prop extends Listens F m where
  pull : isPull (decode (F.imemFn (F.sm m).pc)).op = true
  delay : (F.sm m).delay = 0
  phase : (F.sm m).divCount = 0
  div : 0 < (F.cfg m).div
  side : ∀ β, Corollary.applySideSet (F.cfg m) (splitDs (F.cfg m) (decode (F.imemFn (F.sm m).pc)).ds) (homeP F m G P β) = homeP F m G P β

/-- If the check `waits` passes, the machine `Waits`. -/
theorem waits_spec {F : ChipState} {m : Fin 3} {G : List (List Nat)} {P : Nat} (h : waits F m G P = true) : Waits F m G P := by
  simp only [waits, Bool.and_eq_true, decide_eq_true_eq, force_eq, everyLane_eq] at h
  obtain ⟨⟨⟨a, b1, b2, b3⟩, c⟩, d⟩ := h
  have a := listens_spec a
  refine { toListens := a, pull := c, delay := b1, phase := b2, div := b3, side := fun β => ?_ }
  have h1 := congrArg ChipState.shared (homeL_mix (m := m) (G := G) (P := P) (F := F) a.solo.size (Nat.le_refl _) β)
  have h2 : (homeL (ones (P + G.length + 40 + 1)) F m G P).sh.mix (lanes β (P + G.length + 40)) = homeP F m G P β := h1
  have h3 := applySideSet_mix (lanes_odd β (P + G.length + 40)) (F.cfg m) (splitDs (F.cfg m) (decode (F.imemFn (F.sm m).pc)).ds)
    (homeL (ones (P + G.length + 40 + 1)) F m G P).sh
  rw [d, h2] at h3
  exact h3.symm

/-- If `a` is similar to `b` and `b` to `c`, then `a` is similar to `c`. -/
theorem Similar.trans {a b c : SMState} (h : Similar a b) (h' : Similar b c) : Similar a c := by
  unfold Similar at h h' ⊢
  conv => lhs; rw [h, h']

/-- A read by the host leaves a similar machine. -/
theorem Similar.read (m : Fin 3) (s : SMState) (op : Option HostOp) : Similar (afterRead m s op) s := by
  cases op with
  | none => rfl
  | some op => cases op with
    | write a v => rfl
    | read a =>
        simp only [afterRead]
        split
        · split <;> rfl
        · rfl

/-- A write by the host leaves a similar machine. -/
theorem Similar.write (s : SMState) (op : Option HostOp) : Similar (afterWrite s op) s := by
  cases op with
  | none => rfl
  | some op => cases op with
    | read a => rfl
    | write a v => simp only [afterWrite]; split <;> rfl

/-- A read by the host changes neither the TX FIFO nor the clock divider. -/
theorem afterRead_same (m : Fin 3) (s : SMState) (op : Option HostOp) : (afterRead m s op).tx = s.tx ∧ (afterRead m s op).divCount = s.divCount := by
  cases op with
  | none => exact ⟨rfl, rfl⟩
  | some op => cases op with
    | write a v => exact ⟨rfl, rfl⟩
    | read a =>
        simp only [afterRead]
        split
        · split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩

/-- A write by the host doesn't change the clock divider. -/
theorem afterWrite_same (s : SMState) (op : Option HostOp) : (afterWrite s op).divCount = s.divCount := by
  cases op with
  | none => rfl
  | some op => cases op with
    | read a => rfl
    | write a v => simp only [afterWrite]; split <;> rfl

section Waiting

variable {F : ChipState} {m : Fin 3} {G : List (List Nat)} {P : Nat} (w : Waits F m G P)
include w

/-- A machine at home stands where the loaded one does, at its `pull`. No delay is left, and no
instruction from anywhere else is waiting. -/
theorem Waits.at_pull {s : SMState} {sh : Shared} (h : Home F m G P s sh) : ¬ (s.delay > 0 ∧ ¬ s.hostExec = true) ∧ s.execPending = none ∧
    s.pc = (F.sm m).pc ∧ s.hostExec = false := by
  obtain ⟨β, h1, -⟩ := h
  have e1 : s.delay = (F.sm m).delay := by rw [h1]; rfl
  have e2 : s.execPending = (F.sm m).execPending := by rw [h1]; rfl
  have e3 : s.pc = (F.sm m).pc := by rw [h1]; rfl
  have e4 : s.hostExec = (F.sm m).hostExec := by rw [h1]; rfl
  exact ⟨by rw [e1, w.delay]; simp, e2.trans w.pending, e3, e4.trans w.host⟩

/-- A machine at home that finds no word goes on waiting. -/
theorem Waits.tick_empty {s : SMState} {sh : Shared} (h : Home F m G P s sh) (ht : s.tx.data = []) (view : Word) :
    SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s = ({ s with txStall := true, stalled := true }, sh) := by
  obtain ⟨a1, a2, a3, a4⟩ := w.at_pull h
  obtain ⟨β, h1, h2⟩ := h
  have hs := w.side β
  rw [← h2] at hs
  obtain ⟨r, hr⟩ := isPull_spec w.pull
  have hw : s.currentWord ⟨view, F.imemFn⟩ = F.imemFn (F.sm m).pc := by simp only [SMState.currentWord, a2, a3]
  have e : Corollary.execOp (F.cfg m) m ⟨view, F.imemFn⟩ sh s (.pull false true r) = { s := { s with txStall := true }, sh := sh, stalled := true } := by
    simp only [Corollary.execOp, Corollary.execPull, w.autopull, Bool.false_eq_true, or_self, false_and, ite_false, ite_true]
    rw [ite_eq_left (by simp [Fifo.isEmpty, ht])]
  unfold SM.tick
  rw [ite_eq_right a1, hw]
  simp only [hr, ite_true, e, hs]

/-- What was in the OSR does not matter to a machine at home that finds a word. -/
theorem Waits.tick_full {s : SMState} {sh : Shared} (h : Home F m G P s sh) (ht : s.tx.data ≠ []) (view o : Word) (n : Nat) :
    SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh { s with osr := o, osrCnt := n } = SM.tick (F.cfg m) m ⟨view, F.imemFn⟩ sh s := by
  obtain ⟨a1, a2, a3, a4⟩ := w.at_pull h
  obtain ⟨r, hr⟩ := isPull_spec w.pull
  have he : ¬ s.tx.isEmpty = true := by simpa [Fifo.isEmpty] using ht
  have e : ∀ s' : SMState, ¬ s'.tx.isEmpty = true → Corollary.execOp (F.cfg m) m ⟨view, F.imemFn⟩ sh s' (.pull false true r) =
      { s := { s' with osr := s'.tx.peek, osrCnt := 0, tx := s'.tx.drop }, sh := sh } := fun s' hs' => by
    simp only [Corollary.execOp, Corollary.execPull, w.autopull, Bool.false_eq_true, or_self, false_and, ite_false]
    rw [ite_eq_right hs']
  have hw : s.currentWord ⟨view, F.imemFn⟩ = F.imemFn (F.sm m).pc := by simp only [SMState.currentWord, a2, a3]
  have hw' : ({ s with osr := o, osrCnt := n } : SMState).currentWord ⟨view, F.imemFn⟩ = F.imemFn (F.sm m).pc := by simp only [SMState.currentWord, a2, a3]
  unfold SM.tick
  rw [ite_eq_right a1, ite_eq_right (show ¬ (({ s with osr := o, osrCnt := n } : SMState).delay > 0 ∧
    ¬ ({ s with osr := o, osrCnt := n } : SMState).hostExec = true) from a1), hw, hw']
  simp only [hr, ite_true, e s he, e { s with osr := o, osrCnt := n } he]

/-- **A clock without a word.** A machine at home stays there and moves no pin, as long as it finds
no word when it executes. Only the host changes its FIFOs. -/
theorem Home.rest {s : SMState} {sh : Shared} (h : Home F m G P s sh) (he : s.divCount = 0 → s.tx.data = []) (view : Word) (op : Option HostOp) :
    Home F m G P (turn F m view sh op s).1 sh ∧ (turn F m view sh op s).2 = sh ∧
      (turn F m view sh op s).1.divCount = (if s.divCount = 0 then (F.cfg m).div - 1 else s.divCount - 1) ∧
      (Clean (turn F m view sh op s).1 → (turn F m view sh op s).1.tx.data = s.tx.data ++ put op ∧
        took m s op ++ (turn F m view sh op s).1.rx.data = s.rx.data) := by
  obtain ⟨r1, r2⟩ := afterRead_same m s op
  have h1 : Home F m G P (afterRead m s op) sh := by
    obtain ⟨β, h1, h2⟩ := h
    exact ⟨β, (Similar.read m s op).trans h1, h2⟩
  have key : (spin F m view sh (afterRead m s op)).2 = sh ∧ Similar (spin F m view sh (afterRead m s op)).1 (afterRead m s op) ∧
      (spin F m view sh (afterRead m s op)).1.divCount = (if s.divCount = 0 then (F.cfg m).div - 1 else s.divCount - 1) ∧
      (spin F m view sh (afterRead m s op)).1.tx = (afterRead m s op).tx ∧ (spin F m view sh (afterRead m s op)).1.rx = (afterRead m s op).rx := by
    simp only [spin, r2]
    by_cases hd : s.divCount = 0
    · simp only [hd, ite_true]
      rw [w.tick_empty h1 (by rw [r1]; exact he hd)]
      refine ⟨rfl, rfl, ?_, rfl, rfl⟩
      simp only [r2, hd, ite_true]
    · simp only [hd, ite_false, r2]
      exact ⟨trivial, rfl, trivial, trivial, trivial⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  obtain ⟨β, h2, h3⟩ := h1
  refine ⟨⟨β, (Similar.write _ op).trans (k2.trans h2), h3⟩, k1, ?_, fun hc => ?_⟩
  · show (afterWrite _ op).divCount = _
    rw [afterWrite_same]; exact k3
  · obtain ⟨-, w1, w2⟩ := afterWrite_clean hc
    obtain ⟨-, v1, v2⟩ := afterRead_clean (turn_clean hc).2.1
    constructor
    · show (afterWrite _ op).tx.data = _
      rw [w1, k4, r1]
    · show took m s op ++ (afterWrite _ op).rx.data = _
      rw [w2]
      show took m s op ++ (spin F m view sh (afterRead m s op)).1.rx.data = _
      rw [k5]; exact v1

/-- The first clock of a frame does not depend on what is in the OSR. -/
theorem Waits.turn_full {s : SMState} {sh : Shared} (h : Home F m G P s sh) (ht : s.tx.data ≠ []) (hd : s.divCount = 0) (view o : Word) (n : Nat)
    (op : Option HostOp) : turn F m view sh op { s with osr := o, osrCnt := n } = turn F m view sh op s := by
  have h1 : Home F m G P (afterRead m s op) sh := by
    obtain ⟨β, h1, h2⟩ := h
    exact ⟨β, (Similar.read m s op).trans h1, h2⟩
  have e : afterRead m { s with osr := o, osrCnt := n } op = { afterRead m s op with osr := o, osrCnt := n } := by
    cases op with
    | none => rfl
    | some op => cases op with
      | write a v => rfl
      | read a =>
          simp only [afterRead]
          split
          · split <;> rfl
          · rfl
  obtain ⟨r1, r2⟩ := afterRead_same m s op
  have k : spin F m view sh (afterRead m { s with osr := o, osrCnt := n } op) = spin F m view sh (afterRead m s op) := by
    have t := w.tick_full h1 (by rw [r1]; exact ht) view o n
    rw [e]
    unfold spin
    rw [ite_eq_left (show ({ afterRead m s op with osr := o, osrCnt := n } : SMState).divCount = 0 from r2.trans hd), ite_eq_left (r2.trans hd), t]
  rw [turn, turn, k]

/-- The first clock of a frame leads to the same chip, whatever is in the OSR. -/
theorem Waits.step_osr {s : SMState} {sh : Shared} (h : Home F m G P s sh) (ht : s.tx.data ≠ []) (hd : s.divCount = 0) (hh : s.hostExec = false)
    (s1 s2 p : BitVec 20) (o : Word) (n : Nat) :
    ((like F m { s with osr := o, osrCnt := n } sh s1 s2).step p none).1 = ((like F m s sh s1 s2).step p none).1 := by
  have e : ∀ s' : SMState, s'.hostExec = false → ((like F m s' sh s1 s2).step p none).1 =
      like F m (turn F m (viewOf F sh s2) sh none s').1 (turn F m (viewOf F sh s2) sh none s').2 p s1 :=
    fun s' hs => step_like w.solo sh s1 s2 p hs (op := none) rfl
  rw [e s hh, e { s with osr := o, osrCnt := n } hh, w.turn_full h ht hd]

end Waiting

end Wave
