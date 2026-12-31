import Corollary.Lanes.Check
import Corollary.Programs.Edges

/-!
# Does the timer catch every edge?

The edge timer watches a pin and tells the host how long each level lasted, a bit like a very small
logic analyzer.

`edges_reports`: it runs on machine 2 at divider 1 and watches a pin that is high, goes low for
`4 + a` clocks, high for `4 + b`, low for 20 and high again, for every `a` and `b` below 64. That's
4,096 waveforms. The four words that it pushes name the four levels in order. If you add up the
reported lengths, every edge comes out 5 or 6 clocks after the true one: 5 for the input
synchronizer and the first pass of the loop, and at most one more because the pin is only looked at
every second clock. So every length is right to within a clock, and the error doesn't add up.

This is about waveforms of this shape, with levels that last at least four clocks, divider 1, and an
RX FIFO that starts empty. Lean's kernel runs the packed chip model of `Corollary.Lanes`, 1,024
waveforms at a time. The levels of all waveforms in a cycle are one big number that a few operations
compute from the cycle (`edgesLevel`), and `edgesLevel_at` proves that each lane gets its own
waveform. The scenario `edges_uart` runs the timer next to the UART transmitter, on the model and on
the Verilog.
-/

namespace Corollary.Proofs

open Programs Lanes

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- Cycle of the first falling edge. -/
def edgesT0 : Nat := 10

/-- The levels that the timer reports for the waveform low `a`, high `b`, low 20, and how many
clocks after each true edge the reported lengths put it. -/
def edgesView (a b : Nat) : List Bool × List Nat :=
  let st := enable (loaded edgesSm (edges 1)) (1 <<< edgesSm)
  let env : Env :=
    .stimulus ((0, BitVec.allOnes 20) :: pinRuns edgesPin edgesT0 [(false, a), (true, b), (false, 20)])
  let words := ((runCollect st env (edgesT0 + a + b + 32)).2.1.sm edgesSm).rx.data.map edgeWord
  let reported := (words.foldl (fun (ts, t) w => (ts ++ [t + w.2], t + w.2)) ([], 0)).1
  let actual := [edgesT0, edgesT0 + a, edgesT0 + a + b, edgesT0 + a + b + 20]
  (words.map (·.1), List.zipWith (· - ·) reported actual)

/-- The pin of the timer during the waveform low `a`, high `b`, low 20. -/
def edgesSched (a b : Nat) : List (Nat × BitVec 20) :=
  (0, BitVec.allOnes 20) :: pinRuns edgesPin edgesT0 [(false, a), (true, b), (false, 20)]

/-- `edgesView` from the words in the RX FIFO. -/
def edgesViewOf (a b : Nat) (rx : List Word) : List Bool × List Nat :=
  let words := rx.map edgeWord
  let reported := (words.foldl (fun (ts, t) w => (ts ++ [t + w.2], t + w.2)) ([], 0)).1
  let actual := [edgesT0, edgesT0 + a, edgesT0 + a + b, edgesT0 + a + b + 20]
  (words.map (·.1), List.zipWith (· - ·) reported actual)

/-- Whether every edge is reported, with its level, 5 or 6 core clocks after it happened. -/
def edgesOk (v : List Bool × List Nat) : Bool :=
  v.1 == [true, false, true, false] && v.2.all fun lag => lag == 5 || lag == 6

/-- What `edgesOk` says: the levels that are reported alternate, and every report comes 5 or 6
clocks after its edge. -/
theorem edgesOk_iff (v : List Bool × List Nat) :
    edgesOk v = true ↔ v.1 = [true, false, true, false] ∧ ∀ lag ∈ v.2, lag = 5 ∨ lag = 6 := by
  simp [edgesOk]

/-! ## The waveforms, packed

Lane `64 a + b` gets the phases `p + a` and `4 + b`, for `a` below `m` and `b` below 64. -/

/-- The lanes with `a + b < y`, `v` being 1 in each of 64 lanes. -/
def edgesSum (v y : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => edgesSum v y m ||| (v % 2 ^ (64 * (y - m))) <<< (64 * (64 * m))

/-- `edgesSum` has a flag in lane `64 a + b` exactly when `a < m` and `a + b < y`. -/
theorem flag_edgesSum {a b y : Nat} (hb : b < 64) : ∀ m,
    flag (edgesSum (ones 64) y m) (64 * a + b) = decide (a < m ∧ a + b < y)
  | 0 => by simp [edgesSum]
  | m + 1 => by
      rw [edgesSum, flag_or, flag_edgesSum hb m, flag, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      by_cases h : m ≤ a
      · have h1 := testBit_ones (n := 64) (a := 64 * (a - m) + b) (i := 0) (by decide)
        rw [show 64 * (64 * a + b) - 64 * (64 * m) = 64 * (64 * (a - m) + b) + 0 by omega, h1, Bool.eq_iff_iff]
        simp
        omega
      · rw [Bool.eq_iff_iff]
        simp
        omega

/-- The lanes whose pin is low in cycle `edgesT0 + x - 1`, for `x` at least 1: the first low phase
is not over, or the second one has begun and is not over. -/
def edgesLow (u v p m x : Nat) : Nat :=
  (u ^^^ (u % 2 ^ (64 * (64 * (x - p))))) |||
    (edgesSum v (x - (p + 4)) m &&& (u ^^^ edgesSum v (x - (p + 24)) m))

/-- The external levels of all lanes in cycle `t`. -/
def edgesLevel (u v p m t : Nat) : Nat :=
  if t < edgesT0 then rep u (BitVec.allOnes 20) else
  rep u (BitVec.allOnes 20) ^^^ ((edgesLow u v p m (t + 1 - edgesT0) &&& u) <<< edgesPin)

/-- In cycle `t` the pin is low if `t` is in one of the two low phases of the waveform, and high
otherwise. All other pads are high. -/
theorem edgesSched_at (a b t : Nat) : extAt (edgesSched a b) t =
    if edgesT0 ≤ t ∧ (t < edgesT0 + a ∨ edgesT0 + a + b ≤ t ∧ t < edgesT0 + a + b + 20) then
      BitVec.allOnes 20 &&& ~~~((1 : BitVec 20) <<< edgesPin) else BitVec.allOnes 20 := by
  simp only [extAt, edgesSched, pinRuns, pinRuns.go, List.filter_cons, List.filter_nil,
    Nat.zero_le, decide_true, ite_true]
  by_cases h1 : edgesT0 ≤ t <;> by_cases h2 : edgesT0 + a ≤ t <;> by_cases h3 : edgesT0 + a + b ≤ t <;>
    by_cases h4 : edgesT0 + a + b + 20 ≤ t <;> simp [h1, h2, h3, h4] <;> omega

/-- `edgesLevel` holds the stimulus of every lane. -/
theorem edgesLevel_at {p m a b : Nat} (ha : a < m) (hb : b < 64) (t : Nat) :
    get 20 (edgesLevel (ones (64 * m)) (ones 64) p m t) (64 * a + b) =
      extAt (edgesSched (p + a) (4 + b)) t := by
  have hn : 64 * a + b < 64 * m := by omega
  rw [edgesSched_at]
  unfold edgesLevel
  by_cases ht : t < edgesT0
  · rw [ite_eq_left ht, ite_eq_right (by omega), get_rep (by decide) hn]
  · have hm : ∀ D, (D &&& ones (64 * m)) &&& ones (64 * m) = D &&& ones (64 * m) := fun D => by
      rw [Nat.and_assoc, Nat.and_self]
    have hlow : flag (edgesLow (ones (64 * m)) (ones 64) p m (t + 1 - edgesT0)) (64 * a + b) =
        decide (edgesT0 ≤ t ∧ (t < edgesT0 + (p + a) ∨ edgesT0 + (p + a) + (4 + b) ≤ t ∧
          t < edgesT0 + (p + a) + (4 + b) + 20)) := by
      have h1 := testBit_ones (n := 64 * m) (a := 64 * a + b) (i := 0) (by decide)
      rw [edgesLow, flag_or, flag_and, flag_xor, flag_xor, flag_ones hn, flag_edgesSum hb, flag_edgesSum hb, flag,
        Nat.testBit_mod_two_pow, show 64 * (64 * a + b) = 64 * (64 * a + b) + 0 by omega, h1, Bool.eq_iff_iff]
      simp
      omega
    rw [ite_eq_right ht]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_get, Nat.testBit_xor, testBit_rep (by decide) (by omega) hn,
      testBit_flag_shl (hm _) (by omega) (by decide), flag_and, flag_ones hn, hlow]
    split
    · rename_i h
      rw [decide_eq_true h]
      revert i
      decide +kernel
    · rename_i h
      rw [decide_eq_false h]
      simp [hi]

/-! ## The run -/

/-- Run the threads `ts` from cycle `c` on for `k` cycles, with the external levels `E t` in cycle
`t`, and evaluate `post` after each of them. -/
def edgesRun (u : Nat) (F : ChipState) (prog : List Instr) (E : Nat → Nat)
    (post : Nat → List Thread → Bool) :
    Nat → Nat → List Thread → List (Nat × Nat × Nat) → Bool
  | 0, _, _, _ => true
  | k + 1, c, ts, R =>
      runOver u F prog [(1, E c)] c ts R fun ts R => force (c + 1) fun c =>
      post c ts && edgesRun u F prog E post k c ts R

/-- When `edgesRun` holds, `post` holds after each of its cycles, for threads that are right about
the run of lane `a`. -/
theorem edgesRun_sound {n a : Nat} (ha : a < n) {F : ChipState}
    {sched : Nat → List (Nat × BitVec 20)} {w : World} {E : Nat → Nat}
    {post : Nat → List Thread → Bool} (hE : ∀ t, get 20 (E t) a = extAt (sched a) t) :
    ∀ (k c : Nat) (ts : List Thread) (R : List (Nat × Nat × Nat)),
      edgesRun (ones n) F (program F) E post k c ts R = true → Right F sched a w c ts R →
      ∀ j, c < j → j ≤ c + k → ∃ ts R, Right F sched a w j ts R ∧ post j ts = true
  | 0, c, ts, R, _, _, j, h1, h2 => by omega
  | k + 1, c, ts, R, h, hr, j, h1, h2 => by
      rw [edgesRun] at h
      obtain ⟨ts', R', h3, h4⟩ := runOver_right ha F sched w
        (fun ts R => force (c + 1) fun c =>
          post c ts && edgesRun (ones n) F (program F) E post k c ts R) [(1, E c)] c ts R
      rw [h3] at h
      simp only [force_eq, Bool.and_eq_true] at h
      have h5 : Right F sched a w (c + 1) ts' R' :=
        h4 hr ⟨fun i hi => by rw [hE]; congr 1; omega, trivial⟩
      by_cases hj : j = c + 1
      · subst hj
        exact ⟨ts', R', h5, h.1⟩
      · exact edgesRun_sound ha hE k (c + 1) ts' R' h.2 h5 j (by omega) (by omega)

/-- The chip with the edge timer loaded and switched on. -/
def edgesChip : ChipState := enable (loaded edgesSm (edges 1)) (1 <<< edgesSm)

/-- The reports are right in every lane whose run is over after exactly `c` cycles, the lanes
`64 a + b` with `c = edgesT0 + (p + a) + (4 + b) + 32`. -/
def edgesPost (p m c : Nat) (ts : List Thread) : Bool :=
  (List.range m).all fun a => force (edgesT0 + (p + a) + 36) fun c0 =>
    decide (c < c0) || decide (c0 + 63 < c) || force (c - c0) fun b =>
      match threadOf (64 * a + b) ts with
      | some t => edgesOk (edgesViewOf (p + a) (4 + b)
          ((t.chip.at edgesChip (64 * a + b)).sm edgesSm).rx.data)
      | none => false

/-- The threads `ts` run until the longest waveform is over, with the check of each. -/
def edgesFrom (u v p m : Nat) (prog : List Instr) (ts : List Thread) : Bool :=
  forceThreads ts fun ts =>
    edgesRun u edgesChip prog (edgesLevel u v p m) (edgesPost p m) (edgesT0 + p + m + 98) 0 ts []

/-- One packed run of `64 m` waveforms. -/
def edgesCheck (p m : Nat) : Bool :=
  force (ones (64 * m)) fun u => force (ones 64) fun v =>
  forceSpine (program edgesChip) fun prog =>
    edgesFrom u v p m prog [⟨u, .of u edgesChip, .stim, .idle⟩]

-- only the kernel evaluates a check, and the elaborator must not try to
attribute [irreducible] edgesFrom edgesCheck

/-- `edgesView` is `edgesViewOf` of the words at the end of the run. -/
theorem edgesView_eq (a b : Nat) : edgesView a b = edgesViewOf a b
    ((runCollect edgesChip (.stimulus (edgesSched a b)) (edgesT0 + a + b + 32)).2.1.sm edgesSm).rx.data := rfl

attribute [local irreducible] edgesRun edgesView edgesChip edgesViewOf edgesOk edgesSched edgesLevel

/-- `edgesCheck` proves the statement for every waveform it runs. -/
theorem edgesView_ok {p m : Nat} (h : edgesCheck p m = true) {a b : Nat} (ha : a < m) (hb : b < 64) :
    (edgesView (p + a) (4 + b)).1 = [true, false, true, false] ∧
      ∀ lag ∈ (edgesView (p + a) (4 + b)).2, lag = 5 ∨ lag = 6 := by
  have hn : 64 * a + b < 64 * m := by omega
  rw [edgesCheck, force_eq, force_eq, forceSpine_eq, edgesFrom, forceThreads_eq] at h
  obtain ⟨ts, R, h1, h2⟩ := edgesRun_sound hn (F := edgesChip)
    (sched := fun x => edgesSched (p + x / 64) (4 + x % 64))
    (w := ⟨edgesChip, .stimulus (edgesSched (p + a) (4 + b)), .idle⟩)
    (fun t => by
      rw [edgesLevel_at ha hb t, show (64 * a + b) / 64 = a by omega,
        show (64 * a + b) % 64 = b by omega]) _ 0 _ _ h
    (fun t ht _ => by
      obtain rfl := List.mem_singleton.mp ht
      have hF : edgesChip.sms.size = numSM := by decide +kernel
      simp only [Thread.at, Chip.at_of hn edgesChip hF, Peer.at, Hosts.at,
        show (64 * a + b) / 64 = a by omega, show (64 * a + b) % 64 = b by omega]
      rfl) (edgesT0 + (p + a) + (4 + b) + 32) (by omega) (by omega)
  have h3 := List.all_eq_true.mp h2 a (List.mem_range.mpr ha)
  simp only [force_eq, show ¬ edgesT0 + (p + a) + (4 + b) + 32 < edgesT0 + (p + a) + 36 by omega,
    show ¬ edgesT0 + (p + a) + 36 + 63 < edgesT0 + (p + a) + (4 + b) + 32 by omega, decide_false, Bool.false_or,
    show edgesT0 + (p + a) + (4 + b) + 32 - (edgesT0 + (p + a) + 36) = b by omega] at h3
  split at h3
  · rename_i t ht
    obtain ⟨h5, h6⟩ := threadOf_mem ht
    have h7 := h1 t h5 h6
    have h8 : (runCollect edgesChip (.stimulus (edgesSched (p + a) (4 + b)))
        (edgesT0 + (p + a) + (4 + b) + 32)).2.1 = t.chip.at edgesChip (64 * a + b) := by
      rw [runCollect_eq, h7]
      rfl
    rw [← h8, ← edgesView_eq] at h3
    exact (edgesOk_iff _).mp h3
  · simp at h3

/-- **Every edge is reported, with its level, 5 or 6 clocks after it happened.** The low phase lasts
4 to 67 clocks and so does the high one. -/
theorem edges_reports :
    ∀ a b : BitVec 6,
      (edgesView (4 + a.toNat) (4 + b.toNat)).1 = [true, false, true, false] ∧
      ∀ lag ∈ (edgesView (4 + a.toNat) (4 + b.toNat)).2, lag = 5 ∨ lag = 6 := by
  have h0 : edgesCheck 4 16 = true := by decide +kernel
  have h1 : edgesCheck 20 16 = true := by decide +kernel
  have h2 : edgesCheck 36 16 = true := by decide +kernel
  have h3 : edgesCheck 52 16 = true := by decide +kernel
  intro a b
  have hb := b.isLt
  have ha := a.isLt
  by_cases c1 : a.toNat < 16
  · exact edgesView_ok h0 c1 hb
  · by_cases c2 : a.toNat < 32
    · have := edgesView_ok h1 (a := a.toNat - 16) (by omega) hb
      rwa [show 20 + (a.toNat - 16) = 4 + a.toNat by omega] at this
    · by_cases c3 : a.toNat < 48
      · have := edgesView_ok h2 (a := a.toNat - 32) (by omega) hb
        rwa [show 36 + (a.toNat - 32) = 4 + a.toNat by omega] at this
      · have := edgesView_ok h3 (a := a.toNat - 48) (by omega) hb
        rwa [show 52 + (a.toNat - 48) = 4 + a.toNat by omega] at this

end Corollary.Proofs
