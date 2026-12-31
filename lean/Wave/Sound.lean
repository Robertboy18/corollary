import Wave.Check

/-!
# What a checked drawing guarantees

`Drawing.sound`: if `Drawing.check` says yes, the model of the chip shows what is drawn, for every
payload and every input waveform that the drawing allows, and at the end it has received exactly the
words that were asked for. `Wave.Pins` carries this over to the RTL pins.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs

/-- The chip `st` when the host switches the machines of `mask` on: idle pads have left their levels
in its input synchronizer. -/
def switched (st : ChipState) (mask : Nat) : ChipState :=
  let p := ((constEnv (BitVec.allOnes 20)).pads 0 st.outputs).1
  enable { st with sync1 := p, sync2 := p } mask

/-- Two lists of rows in a row last as many clocks as both together. -/
theorem total_append (a b : List (Nat × Row)) : total (a ++ b) = total a + total b := by
  induction a with
  | nil => simp [total]
  | cons y a ih => simp only [total, List.cons_append, List.foldr_cons] at ih ⊢; omega

/-- The rows of a drawing take its clocks. -/
theorem Drawing.total_rows (d : Drawing) (gap : Nat → Nat) (u k : Nat) : total (d.rowsFrom u k (d.segments gap)) = d.clocks gap := by
  have key : ∀ (n s k : Nat), d.start gap s + total (d.rowsFrom u k ((List.range' s n).map fun c => (d.len gap c, c))) = d.start gap (s + n) := by
    intro n
    induction n with
    | zero => intro s k; rfl
    | succ n ih =>
        intro s k
        rw [List.range'_succ, List.map_cons, Drawing.rowsFrom, total_append, total_segment, ← Nat.add_assoc,
          show d.start gap s + d.len gap s = d.start gap (s + 1) from rfl, ih, show s + 1 + n = s + (n + 1) by omega]
  have := key d.width 0 k
  rwa [Nat.zero_add, show d.start gap 0 = 0 from rfl, Nat.zero_add, ← List.range_eq_range'] at this

/-- The rows of the columns up to clock `T` take `T` clocks, if there are so many. -/
theorem Drawing.total_upTo (d : Drawing) (u : Nat) : ∀ (sg : List (Nat × Nat)) (T k k' : Nat), T ≤ total (d.rowsFrom u k sg) →
    total (d.rowsFrom u k' (upTo T sg)) = T
  | [], T, _, _, h => by
      have : T ≤ 0 := h
      simp only [upTo, Drawing.rowsFrom, total, List.foldr_nil]; omega
  | x :: sg, T, k, k', h => by
      rw [Drawing.rowsFrom, total_append, total_segment] at h
      unfold upTo
      split
      · rw [Drawing.rowsFrom, total_append, total_segment]; simp [Drawing.rowsFrom, total]
      · rw [Drawing.rowsFrom, total_append, total_segment, d.total_upTo u sg (T - x.1) (k + used x.1 (d.insAt x.2)) _ (by omega)]; omega

/-- If `allBelow` says so, each bit of the word needs only payload bits below `P`. -/
theorem allBelow_spec {P : Nat} {f : Nat → Level} (h : allBelow P f = true) : ∀ i, i < 32 → (f i).below P = true := fun i hi =>
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- A level that needs only the bits below `P` needs only those below any larger number. -/
theorem Level.below_mono {P K : Nat} (h : P ≤ K) {x : Level} (hx : x.below P = true) : x.below K = true := by
  cases x with
  | const b => rfl
  | bit i inv => simp only [Level.below, decide_eq_true_eq] at hx ⊢; omega

/-- What a successful check says. `K` counts the payload bits and the free input bits. -/
theorem Drawing.of_check {d : Drawing} {P : Nat} {F : ChipState} {tx : List (Fin 3 × (Nat → Level))}
    {rx : List (Fin 3 × List (Nat → Level))} (h : d.check P F tx rx = true) (gap : Nat → Nat) {K : Nat}
    (hK : d.bitsFrom P (d.segments gap) = K) :
    (∀ c, c < d.width → d.okAt P c = true) ∧ (∀ x ∈ tx, allBelow P x.2 = true) ∧ (∀ x ∈ rx, ∀ f ∈ x.2, allBelow P f = true) ∧
      ∃ c, runRows (ones (K + 1)) F (program F) (d.rowsFrom (ones (K + 1)) P (d.segments gap)) (begin (ones (K + 1)) F tx) = some c ∧
        ∀ x ∈ rx, (c.mach x.1).rx = x.2.map (spread (ones (K + 1)) 32) := by
  unfold Drawing.check at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := List.all_eq_true.mp h1
  have hK0 : d.bitsFrom P (d.segments fun _ => 0) = K := by rw [← hK]; exact (d.bitsFrom_eq gap _ P h1).symm
  rw [force_eq, force_eq, forceSpine_eq, everyLane_eq, hK0, d.markedFast_eq] at h4
  refine ⟨fun c hc => h1 c (List.mem_range.mpr hc), List.all_eq_true.mp h2,
    fun x hx => List.all_eq_true.mp (List.all_eq_true.mp h3 x hx), ?_⟩
  split at h4
  · exact absurd h4 (by simp)
  · rename_i cs hc
    obtain ⟨c, h5, h6⟩ := runMarked_join (d.stretch_rows gap _ _ P h1) hc _ (List.mem_singleton.mpr rfl)
    exact ⟨c, h6, fun x hx => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h4 c h5) x hx)⟩

/-- The words in the FIFOs depend only on the payload bits below `P`. -/
theorem foldl_push_congr {β β' : Nat → Bool} {P : Nat} (hβ : ∀ i, i < P → β' i = β i) : ∀ (tx : List (Fin 3 × (Nat → Level)))
    (st : ChipState), (∀ x ∈ tx, allBelow P x.2 = true) →
    tx.foldl (fun st x => push st x.1 (wordOf β' 32 x.2)) st = tx.foldl (fun st x => push st x.1 (wordOf β 32 x.2)) st
  | [], _, _ => by rw [List.foldl_nil, List.foldl_nil]
  | x :: tx, st, h => by
      rw [List.foldl_cons, List.foldl_cons, wordOf_congr hβ (allBelow_spec (h x List.mem_cons_self))]
      exact foldl_push_congr hβ tx _ fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **Columns in lanes.** `sg` are columns of a drawing, each with its clocks, and the packed run
along their rows leads from `c0` to `c`. Let the world `w` start in the mix of `c0` for the payload
`β`, whatever the bits from `P` on are, with inputs that fit the columns. Then its outputs are as
drawn on every clock, and it ends in the mix of `c` for some choice of the other bits. -/
theorem Drawing.rows_sound {d : Drawing} {P K : Nat} {F : ChipState} {sg : List (Nat × Nat)} (hok : ∀ x ∈ sg, d.okAt P x.2 = true) (hK : d.bitsFrom P sg = K)
    {c0 c : Chip} (hc : runRows (ones (K + 1)) F (program F) (d.rowsFrom (ones (K + 1)) P sg) c0 = some c) (β : Nat → Bool)
    {sched : List (Nat × BitVec 20)} (hin : AlongC (fun c t => d.Allows β c (extAt sched t)) sg 0) {w : World}
    (hw : ∀ β' : Nat → Bool, (∀ i, i < P → β' i = β i) → w = ⟨c0.mix F (lanes β' K), .stimulus sched, .idle⟩) :
    AlongC (fun c t => d.Shown β c (w.run t).2.st.outputs) sg 0 ∧ ∃ β' : Nat → Bool, (∀ i, i < P → β' i = β i) ∧
      (w.run (total (d.rowsFrom (ones (K + 1)) P sg))).2 = ⟨c.mix F (lanes β' K), .stimulus sched, .idle⟩ := by
  have hb : ∀ x ∈ sg, ((d.insAt x.2).all fun x => x.2.below P) = true := fun x hx => by
    have := hok x hx
    simp only [Drawing.okAt, Bool.and_eq_true] at this
    exact this.1.1.1
  obtain ⟨β', hβ, hE⟩ := exists_bits d (extAt sched) (P := P) (K := K) sg P 0 β (Nat.le_refl _) (Nat.le_of_eq hK) hb
    (hin.mono fun x _ j h => ⟨fun y hy => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
        rw [List.mem_filter, decide_eq_true_eq] at hl
        rw [Line.cellAt_eq]
        exact h.1 l hl.1 hl.2,
      fun p hp hn => h.2 p hp fun l hl hs => hn _ (d.mem_insAt hl hs x.2)⟩)
  obtain ⟨r1, r2⟩ := runRows_sound (lanes_odd β' K) F hc (w := w) (t := 0) (by rw [hw β' hβ]; rfl) hE
  rw [Nat.zero_add] at r1
  refine ⟨(rows_shown d (β := β') (hK ▸ d.le_bitsFrom sg P) (fun t => (w.run t).2.st.outputs) sg P 0 hok r2).mono fun x hx j h => ?_, β', hβ, r1⟩
  exact d.shown_congr (hok x hx) hβ fun l hl hs => h _ (d.mem_outsAt hl hs x.2)

/-- **One evaluation, every payload, every input waveform, every length of the breaks.** If the
check of a drawing succeeds, then for all payload bits `β`, all `gap` and every stimulus `sched`
whose levels fit the drawing, the run of the chip model that starts with the words `tx` in the TX
FIFOs shows what is drawn on every clock of the drawing, and at its end the RX FIFOs named in `rx`
hold exactly the words given there. -/
theorem Drawing.sound {d : Drawing} {P : Nat} {F : ChipState} {tx : List (Fin 3 × (Nat → Level))} {rx : List (Fin 3 × List (Nat → Level))}
    (hF : F.sms.size = numSM) (h : d.check P F tx rx = true) (gap : Nat → Nat) (β : Nat → Bool) {sched : List (Nat × BitVec 20)}
    (hin : d.Fits gap β (extAt sched)) {w : World}
    (hw : w = ⟨tx.foldl (fun st x => push st x.1 (wordOf β 32 x.2)) F, .stimulus sched, .idle⟩) :
    d.Shows gap β (fun t => (w.run t).2.st.outputs) ∧
      ∀ x ∈ rx, ((w.run (d.clocks gap)).2.st.sm x.1).rx.data = x.2.map (wordOf β 32) := by
  obtain ⟨K, hK⟩ : ∃ K, d.bitsFrom P (d.segments gap) = K := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, c, hc, h4⟩ := Drawing.of_check h gap hK
  have hPK : P ≤ K := hK ▸ d.le_bitsFrom (d.segments gap) P
  obtain ⟨r1, β', hβ, r2⟩ := Drawing.rows_sound (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact h1 c (List.mem_range.mp hc)) hK hc β ((alongC_segments d gap).mpr hin) (w := w) fun β' hβ => by
    rw [begin_mix hF tx fun x hx i hi => Level.below_mono hPK (allBelow_spec (h2 x hx) i hi), foldl_push_congr hβ tx F h2, hw]
  rw [Drawing.total_rows] at r2
  refine ⟨(alongC_segments d gap).mp r1, fun x hx => ?_⟩
  rw [r2]
  show ((c.mix F (lanes β' K)).sm x.1).rx.data = _
  rw [mach_mix]
  show (c.mach x.1).rx.map (mix 32 (lanes β' K)) = _
  rw [h4 x hx, List.map_map]
  apply List.map_congr_left
  intro f hf
  have hb := allBelow_spec (h3 x hx f hf)
  rw [Function.comp, mix_spread β' (by decide) fun i hi => Level.below_mono hPK (hb i hi)]
  exact wordOf_congr hβ hb

end Wave
