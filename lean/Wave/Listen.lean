import Wave.Stream

/-!
# Listening for successive drawings

`Drawing.frames_on_pins` is about programs that wait for a word of the host. A receiver waits for
its wire, and a device that follows the clock of another chip waits for that. There the world
outside decides what comes next and when. So here are several drawings, each with the words that the
program takes for it and those that come in. They may come in any order and as often as they like,
each time with another payload and with breaks of another length.

`hears` (`Wave.Again`) is one evaluation for each drawing, and `hears_on_pins` is the theorem about
all their sequences at the RTL pins. The host loads the program, switches it on, and
keeps writing and reading words over SPI while the drawings come one after the other.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs Rtl Rtl.Chip

/-! ## The chip between two drawings -/

/-- The machine, the shared state and the synchronizer are as in `F` but for the bits of the groups
`G`, the levels of the pins `N` in the synchronizer, the OSR if that is `free`, and the place, which
is one of `D`. -/
structure Rest (F : ChipState) (m : Fin 3) (G : List (List Nat)) (N : List Nat) (D : List Stop) (free : Bool) (P : Nat) (s : SMState) (sh : Shared) (s1 s2 : BitVec 20) :
    Prop where
  home : Home F m G P { s with pc := (F.sm m).pc } sh
  osr : free = true ∨ s.osr = (F.sm m).osr ∧ s.osrCnt = (F.sm m).osrCnt
  place : ∃ q ∈ D, s.pc = q.pc ∧ s.divCount = q.phase ∧
    ∀ i, i < 20 → i ∉ N → s1.getLsbD i = q.sync1.getLsbD i ∧ s2.getLsbD i = q.sync2.getLsbD i

/-- Mixed, the lanes of `restL` are a chip like `F` at the place `q`, with the bits `β` in the
groups `G` and on the pins `N`. -/
theorem restL_mix {F : ChipState} {m : Fin 3} {G : List (List Nat)} {N : List Nat} {P K : Nat} {q : Stop} (hF : F.sms.size = numSM) (hK : P + G.length + 40 ≤ K)
    (β : Nat → Bool) : (restL (ones (K + 1)) F m G N P q).mix F (lanes β K) = like F m { homeS F m G P β with pc := q.pc, divCount := q.phase } (homeP F m G P β)
      (wordOf β 20 (syncLevel N q.sync1 (P + G.length))) (wordOf β 20 (syncLevel N q.sync2 (P + G.length + 20))) := by
  have below : ∀ (s : BitVec 20) (k : Nat), k + 20 ≤ K → ∀ i, i < 20 → (syncLevel N s k i).below K = true := fun s k hk i hi => by
    unfold syncLevel
    split
    · simp only [Level.below, decide_eq_true_eq]; omega
    · rfl
  have h := homeL_mix (m := m) (G := G) (P := P) hF hK β
  have e1 : ((homeL (ones (K + 1)) F m G P).mach m).mix (lanes β K) = homeS F m G P β := by rw [← mach_mix F, h, sm_like hF, ite_eq_left rfl]
  have e2 : (homeL (ones (K + 1)) F m G P).sh.mix (lanes β K) = homeP F m G P β := congrArg ChipState.shared h
  rw [restL, put_mix, h, like_like, mix_spread β (by decide) (below _ _ (by omega)), mix_spread β (by decide) (below _ _ (by omega)), e2]
  congr 1
  show ({ ((homeL (ones (K + 1)) F m G P).mach m).mix (lanes β K) with pc := q.pc, divCount := q.phase } : SMState) = _
  rw [e1]

/-- The machine and the pins that were put in are there. -/
theorem mach_put (c : Chip) (m : Fin 3) (M : Mach) (p : Lanes.Pins) : (c.put m M p).mach m = M ∧ (c.put m M p).sh = p := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  match m with
  | 0 | 1 | 2 => exact ⟨rfl, rfl⟩

/-- If a packed chip passes the check `restOK`, every mix of its lanes is at rest as `Rest` says. -/
theorem restOK_rest {n : Nat} {S : List Nat} (hS : Odd n S) {F : ChipState} {m : Fin 3} {G : List (List Nat)} {N : List Nat} {D : List Stop}
    {free : Bool} {c : Chip}
    (h : restOK (ones n) F m G N D free c = true) (P : Nat) :
    Rest F m G N D free P ((c.mach m).mix S) (c.sh.mix S) (mix 20 S c.sync1) (mix 20 S c.sync2) := by
  simp only [restOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h3⟩, h5⟩ := h
  obtain ⟨q, hq, h5⟩ := List.any_eq_true.mp h5
  rw [Bool.and_eq_true, decide_eq_true_eq] at h5
  obtain ⟨⟨p1, p2⟩, h5⟩ := h5
  obtain ⟨⟨β, k1, k2⟩, -⟩ := homeOK_home hS h1 P
  rw [(mach_put _ _ _ _).1] at k1
  rw [(mach_put _ _ _ _).2] at k2
  have level : ∀ (X : Nat) (b : Bool) (i : Nat), i < 20 → sameFlag (ones n) (X >>> i) = some b → (mix 20 S X).getLsbD i = b := fun X b i hi h => by
    rw [getLsbD_mix, decide_eq_true hi, Bool.true_and]
    refine parity_const hS fun a ha => ?_
    have := sameFlag_spec h a ha
    rwa [flag, Nat.testBit_shiftRight, Nat.add_comm] at this
  refine ⟨⟨β, ?_, k2⟩, h3.imp id fun h3 => ⟨?_, h3.2⟩, q, hq, p1, p2, fun i hi hn => ?_⟩
  · have := congrArg (fun r : SMState => { r with divCount := (c.mach m).divCount }) k1
    exact this
  · show mix 32 S (c.mach m).osr = _
    rw [h3.1]; exact mix_rep hS (by decide) _
  · have := List.all_eq_true.mp h5 i (List.mem_range.mpr hi)
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    exact (this.resolve_left hn).imp (level _ _ i hi) (level _ _ i hi)

/-! ## One of the drawings -/

/-- What the check of a piece says about every length of the breaks and every place at the start. -/
theorem Piece.of_check {x : Piece} {P : Nat} {F : ChipState} {m : Fin 3} {G : List (List Nat)} {N : List Nat} {D : List Stop} {free : Bool}
    (h : x.check P F m G N D free = true) :
    (0 < x.d.width ∧ 0 < x.d.unit ∧ x.tx.length ≤ fifoDepth) ∧ (∀ c, c < x.d.width → x.d.okAt P c = true) ∧ (∀ g ∈ x.tx, allBelow P g = true) ∧
    (∀ g ∈ x.rx, allBelow P g = true) ∧ ∀ (gap : Nat → Nat) (q : Stop), q ∈ D → ∃ K c, x.d.bitsFrom (P + G.length + 40) (x.d.segments gap) = K ∧
      runRows (ones (K + 1)) F (program F) (x.d.rowsFrom (ones (K + 1)) (P + G.length + 40) (x.d.segments gap))
        (x.tx.foldl (fun c f => c.act (some (.push m (spread (ones (K + 1)) 32 f)))) (restL (ones (K + 1)) F m G N P q)) = some c ∧
      restOK (ones (K + 1)) F m G N D free c = true ∧
      ((c.mach m).tx = [] ∧ (c.mach m).rx = x.rx.map (spread (ones (K + 1)) 32) ∧ (c.mach m).txStall = false ∧ (c.mach m).rxStall = false) := by
  unfold Piece.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, force_eq, forceSpine_eq, everyLane_eq, Drawing.markedFast_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have h1 := List.all_eq_true.mp h1
  refine ⟨h0, fun c hc => h1 c (List.mem_range.mpr hc), List.all_eq_true.mp h2, List.all_eq_true.mp h3, fun gap q hq => ?_⟩
  have hK : x.d.bitsFrom (P + G.length + 40) (x.d.segments gap) = x.d.bitsFrom (P + G.length + 40) (x.d.segments fun _ => 0) :=
    x.d.bitsFrom_eq gap _ _ h1
  split at h4
  · exact absurd h4 (by simp)
  · rename_i cs hc
    obtain ⟨c, h5, h6⟩ := runMarked_join (x.d.stretch_rows gap _ _ (P + G.length + 40) h1) hc _ (List.mem_map_of_mem hq)
    have h7 := List.all_eq_true.mp h4 c h5
    rw [Bool.and_eq_true, decide_eq_true_eq] at h7
    exact ⟨_, c, hK, h6, h7⟩

/-- Words in lanes go into the TX FIFO of every mix. -/
theorem pushes_mix {β : Nat → Bool} {K : Nat} {F : ChipState} {m : Fin 3} : ∀ (tx : List (Nat → Level)) (c : Chip) (st : ChipState),
    (∀ f ∈ tx, ∀ i, i < 32 → (f i).below K = true) → c.mix F (lanes β K) = st →
    (tx.foldl (fun c f => c.act (some (.push m (spread (ones (K + 1)) 32 f)))) c).mix F (lanes β K) =
      (tx.map (wordOf β 32)).foldl (fun st v => push st m v) st
  | [], _, _, _, h => h
  | f :: tx, c, st, h, hc => by
      rw [List.foldl_cons, List.map_cons, List.foldl_cons]
      exact pushes_mix tx _ _ (fun g hg => h g (List.mem_cons_of_mem _ hg)) (by rw [push_mix, hc, mix_spread β (by decide) (h f List.mem_cons_self)])

section Piece

variable {x : Piece} {P : Nat} {F : ChipState} {m : Fin 3} {G : List (List Nat)} {N : List Nat} {D : List Stop} {free : Bool}
  (h : x.check P F m G N D free = true) (hF : Listens F m)
  (hw : free = true → Waits F m G P ∧ (∀ q ∈ D, q.pc = (F.sm m).pc ∧ q.phase = 0) ∧ x.tx ≠ [])
include h hF hw

/-- A piece from a chip at rest, when its words are there and the host does nothing. -/
theorem Piece.run {s : SMState} {sh : Shared} {s1 s2 : BitVec 20} (hr : Rest F m G N D free P s sh s1 s2) (gap : Nat → Nat) (β : Nat → Bool)
    {sched : List (Nat × BitVec 20)} (hin : x.d.Fits gap β (extAt sched)) :
    ∃ (b : SMState) (B : Nat → ChipState), B 0 = like F m b sh s1 s2 ∧ (∀ n, Runs B (fun _ => none) (padOf sched) n) ∧ Similar s b ∧
      (s.osr = b.osr ∧ s.osrCnt = b.osrCnt ∧ s.divCount = b.divCount) ∧ b.tx.data = x.tx.map (wordOf β 32) ∧ b.rx.data = [] ∧
      b.execPending = none ∧ b.hostExec = false ∧ x.d.Shows gap β (fun t => (B t).outputs) ∧
      Rest F m G N D free P ((B (x.d.clocks gap)).sm m) (B (x.d.clocks gap)).shared (B (x.d.clocks gap)).sync1 (B (x.d.clocks gap)).sync2 ∧
      ((B (x.d.clocks gap)).sm m).tx.data = [] ∧ ((B (x.d.clocks gap)).sm m).rx.data = x.rx.map (wordOf β 32) ∧
      ((B (x.d.clocks gap)).sm m).txStall = false ∧ ((B (x.d.clocks gap)).sm m).rxStall = false := by
  obtain ⟨⟨βh, h1, h2⟩, h3, ⟨pc, ph, y1, y2⟩, h5, q1, q2, h6⟩ := hr
  dsimp only at q1 q2 h6
  subst q1 q2
  obtain ⟨⟨w1, w2, w3⟩, ok, put, got, runs⟩ := Piece.of_check h
  obtain ⟨K, c, hK, hc, g1, g2, g3, g4, g5⟩ := runs gap ⟨s.pc, s.divCount, y1, y2⟩ h5
  have hPK : P + G.length + 40 ≤ K := hK ▸ x.d.le_bitsFrom _ _
  have hT : x.d.clocks gap ≠ 0 := by
    have h1 : x.d.start gap (0 + 1) ≤ x.d.clocks gap := x.d.start_le gap w1
    have h2 : x.d.unit ≤ x.d.start gap (0 + 1) := by simp only [Drawing.start, Drawing.len]; omega
    omega
  -- the bits of the payload, of the family and of the synchronizer
  let β1 : Nat → Bool := fun i => if i < P then β i else if i < P + G.length then βh i else
    if i < P + G.length + 20 then s1.getLsbD (i - (P + G.length)) else s2.getLsbD (i - (P + G.length + 20))
  have e1 : ∀ i, i < P → β1 i = β i := fun i hi => by simp only [β1, hi, ite_true]
  let b0 : SMState := { homeS F m G P βh with pc := s.pc, divCount := s.divCount, tx := ⟨(F.sm m).tx.data ++ x.tx.map (wordOf β 32)⟩ }
  have start : ∀ β' : Nat → Bool, (∀ i, i < P + G.length + 40 → β' i = β1 i) →
      (x.tx.foldl (fun c f => c.act (some (.push m (spread (ones (K + 1)) 32 f)))) (restL (ones (K + 1)) F m G N P ⟨s.pc, s.divCount, y1, y2⟩)).mix F (lanes β' K) =
        like F m b0 sh s1 s2 := by
    intro β' hβ
    obtain ⟨c1, c2⟩ := home_congr (F := F) (m := m) (G := G) (P := P) (β := βh) (β' := β') fun j hj => by
      rw [hβ _ (by omega)]
      simp only [β1]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have c3 : wordOf β' 20 (syncLevel N y1 (P + G.length)) = s1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_wordOf _ _ hi, syncLevel]
      split
      · simp only [Level.at, Bool.xor_false]
        rw [hβ _ (by omega)]
        simp only [β1]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      · rename_i hn; exact (h6 i hi hn).1.symm
    have c4 : wordOf β' 20 (syncLevel N y2 (P + G.length + 20)) = s2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_wordOf _ _ hi, syncLevel]
      split
      · simp only [Level.at, Bool.xor_false]
        rw [hβ _ (by omega)]
        simp only [β1]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      · rename_i hn; exact (h6 i hi hn).2.symm
    have c5 : x.tx.map (wordOf β' 32) = x.tx.map (wordOf β 32) := List.map_congr_left fun f hf =>
      wordOf_congr (fun i hi => (hβ i (by omega)).trans (e1 i hi)) (allBelow_spec (put f hf))
    rw [pushes_mix x.tx _ _ (fun f hf i hi => Level.below_mono (by omega) (allBelow_spec (put f hf) i hi)) (restL_mix hF.solo.size hPK β'), c1, c2, c3, c4,
      c5, ← h2]
    exact pushes_like hF.solo.size sh s1 s2 _ _ (by
      show (F.sm m).tx.data.length + _ ≤ _
      rw [hF.tx, List.length_map, List.length_nil, Nat.zero_add]; exact w3)
  obtain ⟨r1, β', hβ, r2⟩ := Drawing.rows_sound (fun y hy => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
      exact Drawing.okAt_mono (by omega) (ok c (List.mem_range.mp hc))) hK hc β1 (sched := sched)
    ((alongC_segments x.d gap).mpr fun c t ht => x.d.allows_congr (ok c ht.1) e1 (hin c t ht))
    (w := ⟨like F m b0 sh s1 s2, .stimulus sched, .idle⟩) fun β' hβ => by rw [start β' hβ]
  rw [Drawing.total_rows] at r2
  have r1 := (alongC_segments x.d gap).mp r1
  -- the same run from a machine that has the OSR of `s`
  let b : SMState := { b0 with osr := s.osr, osrCnt := s.osrCnt }
  let W := alone (like F m b0 sh s1 s2) sched
  let B : Nat → ChipState := fun j => if j = 0 then like F m b sh s1 s2 else W j
  have r2 : W (x.d.clocks gap) = c.mix F (lanes β' K) := congrArg World.st r2
  have hb : b0.tx.data = x.tx.map (wordOf β 32) := by show (F.sm m).tx.data ++ _ = _; rw [hF.tx]; rfl
  have first : ∀ p, ((like F m b sh s1 s2).step p none).1 = ((like F m b0 sh s1 s2).step p none).1 := fun p => by
    rcases h3 with h3 | ⟨h3, h4⟩
    · obtain ⟨v1, v2, v3⟩ := hw h3
      obtain ⟨h5, h7⟩ := v2 _ h5
      have h8 : Similar b0 (homeS F m G P βh) := congrArg (fun p => ({ b0 with pc := p } : SMState)) h5
      exact v1.step_osr (s := b0) ⟨βh, h8, h2⟩ (by rw [hb]; simpa using v3) h7 hF.host s1 s2 p s.osr s.osrCnt
    · have e : b = b0 := (congrArg (fun o => ({ b0 with osr := o, osrCnt := s.osrCnt } : SMState)) h3).trans
        (congrArg (fun n => ({ b0 with osr := (F.sm m).osr, osrCnt := n } : SMState)) h4)
      rw [e]
  have hB : ∀ n, Runs B (fun _ => none) (padOf sched) n := fun n j _ => by
    have h7 : W (j + 1) = ((W j).step (padOf sched j (W j).outputs) none).1 := alone_runs _ _ (j + 1) j (Nat.lt_succ_self j)
    show (if j + 1 = 0 then _ else W (j + 1)) = _
    rw [ite_eq_right (Nat.succ_ne_zero j), h7]
    by_cases hj0 : j = 0
    · subst hj0
      show ((like F m b0 sh s1 s2).step (padOf sched 0 (like F m b0 sh s1 s2).outputs) none).1 =
        ((like F m b sh s1 s2).step (padOf sched 0 (like F m b0 sh s1 s2).outputs) none).1
      exact (first _).symm
    · simp only [B, hj0, ite_false]
  have hBT : B (x.d.clocks gap) = c.mix F (lanes β' K) := (ite_eq_right hT).trans r2
  have hs : Similar s b := by
    have h7 := congrArg (fun r : SMState => ({ r with pc := s.pc } : SMState)) h1
    exact h7
  refine ⟨b, B, rfl, hB, hs, ⟨rfl, rfl, rfl⟩, hb, hF.rx, hF.pending, hF.host, fun c t ht => ?_, ?_⟩
  · have e : (B t).outputs = (W t).outputs := by
      by_cases ht0 : t = 0
      · subst ht0; rfl
      · simp only [B, ht0, ite_false]
    show x.d.Shown β c (B t).outputs
    rw [e]
    exact x.d.shown_congr (ok c ht.1) e1 (r1 c t ht)
  · simp only [hBT, mach_mix]
    refine ⟨restOK_rest (lanes_odd β' K) g1 P, ?_, ?_, g4, g5⟩
    · show (c.mach m).tx.map _ = []
      rw [g2]; rfl
    · show (c.mach m).rx.map _ = _
      rw [g3, List.map_map]
      apply List.map_congr_left
      intro g hg
      have hb := allBelow_spec (got g hg)
      rw [Function.comp, mix_spread β' (by decide) fun i hi => Level.below_mono (by omega) (hb i hi)]
      exact wordOf_congr (fun i hi => (hβ i (by omega)).trans (e1 i hi)) hb

/-- **A piece beside its host.** The chip is at rest in clock `e` and has the words of the piece,
and from then on the inputs are those of the drawing. Then the outputs are as drawn, whatever the
host does to the FIFOs in the meantime as long as nothing is lost, the words of the piece come in
behind those that are there, and the chip is at rest again, with the words that have not had their
turn. -/
theorem Piece.heard {A : Nat → ChipState} {ops : Nat → Option HostOp} {sched : List (Nat × BitVec 20)} {e : Nat} {gap : Nat → Nat} {β : Nat → Bool}
    (hA : Runs (fun j => A (e + j)) (fun j => ops (e + j)) (fun j => padOf sched (e + j)) (x.d.clocks gap))
    (ho : ∀ j, j < x.d.clocks gap → fair m (ops (e + j)) = true) (h0 : Of F m (A e))
    (hr : Rest F m G N D free P ((A e).sm m) (A e).shared (A e).sync1 (A e).sync2) {q : List Word}
    (hq : ((A e).sm m).tx.data = x.tx.map (wordOf β 32) ++ q) (hin : x.d.Fits gap β fun t => extAt sched (e + t))
    (hc : Clean ((A (e + x.d.clocks gap)).sm m)) :
    let T := x.d.clocks gap
    x.d.Shows gap β (fun t => (A (e + t)).outputs) ∧
      Rest F m G N D free P ((A (e + T)).sm m) (A (e + T)).shared (A (e + T)).sync1 (A (e + T)).sync2 ∧
      ((A (e + T)).sm m).tx.data = q ++ sent ops e T ∧
      taken m A ops e T ++ ((A (e + T)).sm m).rx.data = ((A e).sm m).rx.data ++ x.rx.map (wordOf β 32) := by
  intro T
  obtain ⟨b, B, b0, hB, b1, ⟨b2, b3, b4⟩, b5, b6, b7, b8, c1, c2, c3, c4, c5, c6⟩ := Piece.run h hF hw hr gap β
    (sched := sched.map fun x => (x.1 - e, x.2)) (fun c t ht => by have := hin c t ht; simp only [extAt_later]; exact this)
  have hB : Runs B (fun _ => none) (fun j => padOf sched (e + j)) T := fun j hj => by
    have hp : ∀ o, padOf (sched.map fun x => (x.1 - e, x.2)) j o = padOf sched (e + j) o := fun o => by
      have := congrArg Prod.fst (pads_later e (.stimulus sched) j o)
      exact this
    show B (j + 1) = ((B j).step (padOf sched (e + j) (B j).outputs) none).1
    rw [← hp]; exact hB T j hj
  have hB0 : Of F m (B 0) := by rw [b0]; exact Of.like hF.solo (A e).shared (A e).sync1 (A e).sync2 b8
  have hBs : (B 0).sm m = b := by rw [b0, sm_like hF.solo.size, ite_eq_left rfl]
  have f0 : Follows q ((A e).sm m).rx.data [] ((A e).sm m) b := by
    have h2 := b1
    unfold Similar at h2
    rw [b2, b3, b4] at h2
    exact ⟨h2, by rw [hq, b5], by rw [b6, List.append_nil]; rfl⟩
  have key := Runs.follows hF.solo hF.autopull hF.plain hA hB ho h0 hB0 hc c5 c6 (by rw [hBs]; exact f0) (by rw [hBs]; exact b7)
    (by rw [b0]; exact ⟨rfl, rfl, rfl⟩)
  have oA : ∀ j, j ≤ T → (A (e + j)).outputs = (B j).outputs := fun j hj => by
    have i3 : (A (e + j)).shared = (B j).shared := (key j hj).2.2.1
    have o1 : Of F m (A (e + j)) := hA.of hF.solo ho h0 j hj
    have o2 : Of F m (B j) := hB.of hF.solo (fun _ _ => rfl) hB0 j hj
    rw [o1.eq, o2.eq, i3]; rfl
  obtain ⟨⟨k1, k2, k3⟩, -, k4, k5, k6⟩ := key T (Nat.le_refl _)
  rw [show ((B T).sm m).tx.data = [] from c3, sent_from] at k2
  rw [show ((B T).sm m).rx.data = _ from c4, taken_from] at k3
  have k1 : (A (e + T)).sm m = { (B T).sm m with
    tx := ((A (e + T)).sm m).tx, rx := ((A (e + T)).sm m).rx, stalled := ((A (e + T)).sm m).stalled, txOver := ((A (e + T)).sm m).txOver
    rxUnder := ((A (e + T)).sm m).rxUnder, rxStall := ((A (e + T)).sm m).rxStall, txStall := ((A (e + T)).sm m).txStall } := k1
  have e1 : ((A (e + T)).sm m).osr = ((B T).sm m).osr := by rw [k1]
  have e2 : ((A (e + T)).sm m).osrCnt = ((B T).sm m).osrCnt := by rw [k1]
  have e3 : ((A (e + T)).sm m).divCount = ((B T).sm m).divCount := by rw [k1]
  have e4 : ((A (e + T)).sm m).pc = ((B T).sm m).pc := by rw [k1]
  have k7 : Similar ((A (e + T)).sm m) ((B T).sm m) := by
    show (A (e + T)).sm m = _
    rw [e1, e2, e3]
    exact k1
  have k8 : Similar { (A (e + T)).sm m with pc := (F.sm m).pc } { (B T).sm m with pc := (F.sm m).pc } := by
    have h7 := congrArg (fun r : SMState => ({ r with pc := (F.sm m).pc } : SMState)) k7
    exact h7
  obtain ⟨⟨βe, s1, s2⟩, s3, q', s5, p1, p2, s6⟩ := c2
  refine ⟨fun c t ht => ?_, ⟨⟨βe, Similar.trans k8 s1, k4.trans s2⟩, s3.imp id fun s3 => ⟨e1.trans s3.1, e2.trans s3.2⟩, q', s5, e4.trans p1, e3.trans p2, ?_⟩, by simpa using k2,
    by simpa using k3⟩
  · have ht' : t < T := Nat.lt_of_lt_of_le ht.2.2 (x.d.start_le gap ht.1)
    show x.d.Shown β c (A (e + t)).outputs
    rw [oA t (by omega)]
    exact c1 c t ht
  · rw [show (A (e + T)).sync1 = _ from k5, show (A (e + T)).sync2 = _ from k6]; exact s6

end Piece

/-! ## One after the other -/

/-- A piece as it comes: with its payload, and with how much longer each of its breaks lasts. -/
structure Played where
  piece : Piece
  β : Nat → Bool
  gap : Nat → Nat := fun _ => 0

/-- The clocks that the piece takes. -/
def Played.clocks (p : Played) : Nat := p.piece.d.clocks p.gap

/-- The words that the program takes for the piece. -/
def Played.sends (p : Played) : List Word := p.piece.tx.map (wordOf p.β 32)

/-- The words that the piece brings in. -/
def Played.gets (p : Played) : List Word := p.piece.rx.map (wordOf p.β 32)

/-- The clocks of the pieces `ps` together. -/
def lengthOf (ps : List Played) : Nat := (ps.map Played.clocks).sum

/-- The pieces `ps` come one after the other from clock `e` on, and `Q p t` holds for each piece `p`
and the clock `t` in which it begins. -/
def InTurn (Q : Played → Nat → Prop) : List Played → Nat → Prop
  | [], _ => True
  | p :: ps, e => Q p e ∧ InTurn Q ps (e + p.clocks)

/-- The words `ws`, each with the clock from which on it is there, are those that the pieces `ps`
take, in order, and each is there when its piece begins. The first piece begins in clock `e`. -/
def InTime : List Played → Nat → List (Nat × Word) → Prop
  | [], _, ws => ws = []
  | p :: ps, e, ws => ∃ now later, ws = now ++ later ∧ now.map (·.2) = p.sends ∧ (∀ w ∈ now, w.1 ≤ e) ∧ InTime ps (e + p.clocks) later

/-- If no piece takes a word, the host is in time without sending any. -/
theorem InTime.none : ∀ {ps : List Played} {e : Nat}, (∀ p ∈ ps, p.piece.tx = []) → InTime ps e []
  | [], _, _ => rfl
  | p :: ps, e, h => ⟨[], [], rfl, by simp [Played.sends, h p List.mem_cons_self], fun _ hw => absurd hw List.not_mem_nil,
      InTime.none fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- If `R` follows from `Q` for each piece, it holds for the pieces in turn as well. -/
theorem InTurn.mono {Q R : Played → Nat → Prop} : ∀ {ps : List Played} {e : Nat},
    (∀ p ∈ ps, ∀ t, t + p.clocks ≤ e + lengthOf ps → Q p t → R p t) → InTurn Q ps e → InTurn R ps e
  | [], _, _, _ => trivial
  | p :: ps, e, h, hq => by
      have hl : lengthOf (p :: ps) = p.clocks + lengthOf ps := by simp [lengthOf]
      exact ⟨h p List.mem_cons_self e (by omega) hq.1, hq.2.mono fun q hq t ht => h q (List.mem_cons_of_mem _ hq) t (by omega)⟩

/-- `InTurn` stays the same if the clocks are counted from clock `k` on. -/
theorem InTurn.later {Q : Played → Nat → Prop} {k : Nat} : ∀ {ps : List Played} {e : Nat}, InTurn Q ps (k + e) ↔ InTurn (fun p t => Q p (k + t)) ps e
  | [], _ => Iff.rfl
  | p :: ps, e => and_congr Iff.rfl (by rw [Nat.add_assoc]; exact InTurn.later)

/-- The words that the host writes in the `n` clocks from `e` on, each with the clock from which on
it is there. -/
def coming (ops : Nat → Option HostOp) (e n : Nat) : List (Nat × Word) := (List.range' e n).flatMap fun t => (put (ops t)).map fun v => (t + 1, v)

/-- The words that the host writes in two stretches of clocks, one after the other, are those of the
first and then those of the second. -/
theorem coming_add (ops : Nat → Option HostOp) (e a b : Nat) : coming ops e (a + b) = coming ops e a ++ coming ops (e + a) b := by
  rw [coming, ← List.range'_append_1, List.flatMap_append]; rfl

/-- Without their clocks, the words of `coming` are the words that the host writes. -/
theorem coming_words (ops : Nat → Option HostOp) (e n : Nat) : (coming ops e n).map (·.2) = sent ops e n := by
  simp only [coming, sent, List.map_flatMap, List.map_map, Function.comp_def, List.map_id']

/-- Each word of `coming` is there after clock `e`, not before. -/
theorem coming_late {ops : Nat → Option HostOp} {e n : Nat} : ∀ w ∈ coming ops e n, e < w.1 := fun w hw => by
  obtain ⟨t, ht, h1⟩ := List.mem_flatMap.mp hw
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp h1
  have := (List.mem_range'_1.mp ht).1
  show e < t + 1
  omega

/-- Of the words `tl ++ ar` the first ones, `now`, are there by clock `e`, and those of `ar` come
later. So `now` is a part of `tl`. -/
theorem split_early {α : Type} {now later tl ar : List (Nat × α)} {e : Nat} (h : now ++ later = tl ++ ar) (h1 : ∀ w ∈ now, w.1 ≤ e)
    (h2 : ∀ w ∈ ar, e < w.1) : ∃ a, tl = now ++ a ∧ later = a ++ ar := by
  rcases List.append_eq_append_iff.mp h with ⟨a, h3, h4⟩ | ⟨c, h3, h4⟩
  · exact ⟨a, h3, h4⟩
  · cases c with
    | nil => exact ⟨[], by simpa using h3.symm, by simpa using h4.symm⟩
    | cons w c =>
        have a1 := h1 w (by rw [h3]; simp)
        have a2 := h2 w (by rw [h4]; simp)
        omega

/-- **One drawing after the other, on the model.** The chip `A` starts as `F` with the words `vs` in
the TX FIFO of machine `m`, and for `T` clocks, those of the pieces `ps` together, the host writes
words for this machine, reads its RX FIFO or reads other registers, in any clocks (`ho`). The inputs
are those of the pieces, one after the other (`hin`), the words are those that they take, each there
when its piece begins (`ht`), and nothing was lost, as the debug flags say at the end (`hc`). Then
the outputs are as drawn in every piece, and the words that the host has read, with those that are
still in the FIFO, are the words of the pieces in order. -/
theorem hears_stream {P : Nat} {F : ChipState} {m : Fin 3} {G : List (List Nat)} {N : List Nat} {D : List Stop} {l : List Piece}
    (h : hears P F m G N D l = true)
    {A : Nat → ChipState} {ops : Nat → Option HostOp} {sched : List (Nat × BitVec 20)} {T : Nat} (hA : Runs A ops (padOf sched) T)
    (ho : ∀ t, t < T → fair m (ops t) = true) {vs : List Word} (hv : vs.length ≤ fifoDepth) (h0 : A 0 = vs.foldl (fun st v => push st m v) F)
    (hc : Clean ((A T).sm m)) {ps : List Played} (hp : ∀ p ∈ ps, p.piece ∈ l) (hT : lengthOf ps = T)
    (hin : InTurn (fun p e => p.piece.d.Fits p.gap p.β fun t => extAt sched (e + t)) ps 0) (ht : InTime ps 0 (vs.map (fun v => (0, v)) ++ arriving ops T)) :
    InTurn (fun p e => p.piece.d.Shows p.gap p.β fun t => (A (e + t)).outputs) ps 0 ∧
      taken m A ops 0 T ++ ((A T).sm m).rx.data = ps.flatMap Played.gets := by
  -- the check for one value of `free`, and what that says
  obtain ⟨hF, D, hD, free, hl, hfree⟩ : Listens F m ∧ ∃ D, atStart F m ∈ D ∧ ∃ free, (∀ x ∈ l, x.check P F m G N D free = true) ∧
      (free = true → Waits F m G P ∧ (∀ q ∈ D, q.pc = (F.sm m).pc ∧ q.phase = 0) ∧ ∀ x ∈ l, x.tx ≠ []) := by
    simp only [hears, Bool.and_eq_true] at h
    obtain ⟨h1, h3⟩ := h
    refine ⟨listens_spec h1, atStart F m :: D, List.mem_cons_self, pulls P F m G (atStart F m :: D) l, ?_, fun h4 => ?_⟩
    · cases h4 : pulls P F m G (atStart F m :: D) l <;> rw [h4] at h3 <;> exact List.all_eq_true.mp h3
    · simp only [pulls, Bool.and_eq_true] at h4
      exact ⟨waits_spec h4.1.1, fun q hq => of_decide_eq_true (List.all_eq_true.mp h4.1.2 q hq), fun x hx => of_decide_eq_true (List.all_eq_true.mp h4.2 x hx)⟩
  have hS := hF.solo
  have e0 : A 0 = like F m { F.sm m with tx := ⟨vs⟩ } F.shared F.sync1 F.sync2 := by
    have e : F = like F m (F.sm m) F.shared F.sync1 F.sync2 := (of_self hF.host).eq
    rw [h0]
    conv => lhs; rw [e]
    rw [pushes_like hS.size F.shared F.sync1 F.sync2 vs (F.sm m) (by rw [hF.tx, List.length_nil, Nat.zero_add]; exact hv), hF.tx, List.nil_append]
  have s0 : (A 0).sm m = { F.sm m with tx := ⟨vs⟩ } := by rw [e0, sm_like hS.size, ite_eq_left rfl]
  have o0 : Of F m (A 0) := by rw [e0]; exact Of.like hS _ _ _ hF.host
  have key : ∀ (ps : List Played) (e : Nat) (tl : List (Nat × Word)), (∀ p ∈ ps, p.piece ∈ l) → e + lengthOf ps = T →
      Rest F m G N D free P ((A e).sm m) (A e).shared (A e).sync1 (A e).sync2 → ((A e).sm m).tx.data = tl.map (·.2) →
      InTurn (fun p e => p.piece.d.Fits p.gap p.β fun t => extAt sched (e + t)) ps e → InTime ps e (tl ++ coming ops e (lengthOf ps)) →
      InTurn (fun p e => p.piece.d.Shows p.gap p.β fun t => (A (e + t)).outputs) ps e ∧
        taken m A ops e (lengthOf ps) ++ ((A T).sm m).rx.data = ((A e).sm m).rx.data ++ ps.flatMap Played.gets := by
    intro ps
    induction ps with
    | nil =>
        intro e _ _ he _ _ _ _
        obtain rfl : e = T := he
        exact ⟨trivial, by simp [taken, lengthOf]⟩
    | cons p ps ih =>
        intro e tl hp he hr hq hin ht
        have hn : lengthOf (p :: ps) = p.clocks + lengthOf ps := by simp [lengthOf]
        have hx := hp p List.mem_cons_self
        obtain ⟨now, later, t1, t2, t3, t4⟩ := ht
        obtain ⟨a, t5, t6⟩ := split_early t1.symm t3 coming_late
        rw [t5, List.map_append, t2] at hq
        obtain ⟨r1, r2, r3, r4⟩ := Piece.heard (hl _ hx) hF (fun h => ⟨(hfree h).1, (hfree h).2.1, (hfree h).2.2 _ hx⟩) (hA.from e p.clocks (by omega))
          (fun j hj => ho _ (by have : j < p.clocks := hj; omega)) (hA.of hS ho o0 e (by omega)) hr hq hin.1
          (hA.clean hS ho o0 hc (T - (e + p.clocks)) (e + p.clocks) (by omega))
        have r3 : ((A (e + p.clocks)).sm m).tx.data = (a ++ coming ops e p.clocks).map (·.2) := by rw [List.map_append, coming_words]; exact r3
        have r4 : taken m A ops e p.clocks ++ ((A (e + p.clocks)).sm m).rx.data = ((A e).sm m).rx.data ++ p.gets := r4
        obtain ⟨i1, i2⟩ := ih (e + p.clocks) _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (by omega) r2 r3 hin.2
          (by rw [t6, hn, coming_add, ← List.append_assoc] at t4; exact t4)
        refine ⟨⟨r1, i1⟩, ?_⟩
        rw [hn, taken_add, List.append_assoc, i2, ← List.append_assoc, r4, List.flatMap_cons, List.append_assoc]
  obtain ⟨β, h1, h2⟩ := home_self F m G P
  obtain ⟨k1, k2⟩ := key ps 0 (vs.map fun v => (0, v)) hp (by omega)
    (by rw [s0, e0]; exact ⟨⟨β, Similar.trans (b := F.sm m) rfl h1, h2⟩, .inr ⟨rfl, rfl⟩, _, hD, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩)
    (by rw [s0]; simp [Function.comp_def]) hin (by rw [hT]; exact ht)
  refine ⟨k1, ?_⟩
  rw [hT, show ((A 0).sm m).rx.data = [] by rw [s0]; exact hF.rx] at k2
  exact k2

/-! ## At the pins -/

/-- **One drawing after the other, on the Verilog.** From reset, the host sends over the SPI pins
the writes `ws`, which load a program, then the words `vs` for machine `m`, and switches the
machines of `mask` on. Then it does `xs`: it writes words for machine `m`, reads its RX FIFO or
other registers (`okAct`) and rests, in any order and as often and as long as it likes. From the
switch to the end of the session the input pins have the levels of the pieces `ps`, one after the
other, each of them one of `l`, with any payload and with breaks of any length. Until the switch
they are high. Suppose that the words are those that the pieces take, each there when its piece
begins, and that at the end the debug flags TXOVER, RXUNDER and RXSTALL of the machine are clear, so
that nothing was lost. Then

* the output pins are as drawn in every piece,
* and what the host sees on MISO in its reads of the RX FIFO, with what is still in there at the
  end, are the words of the pieces in order. -/
def Hears (l : List Piece) (ws : List (BitVec 7 × Word)) (m : Fin 3) (mask : Fin 16) : Prop :=
  ∀ (vs : List Word) (xs : List SpiAct) (ps : List Played) (s : List (Nat × BitVec 20)), vs.length ≤ fifoDepth → xs.all (okAct m) = true →
    (∀ p ∈ ps, p.piece ∈ l) → lengthOf ps = 3 + lasting xs → highUntil (onClock ws vs.length) s = true →
    InTurn (fun p e => p.piece.d.Fits p.gap p.β fun t => extAt s (e + t)) ps (onClock ws vs.length) →
    InTime ps 0 (vs.map (fun v => (0, v)) ++ arrivals 3 xs) →
    let acts := bootThen (ws ++ txW m vs) mask xs
    let run := loopF (acts.flatMap SpiAct.wave) 0 resetF (.stimulus s)
    Clean ((absR run.2.1.chip).sm m) →
    InTurn (fun p e => p.piece.d.Shows p.gap p.β fun t => outIn run.1 (e + t)) ps (onClock ws vs.length) ∧
    readsOf (Reg.rxf m) acts (seesF acts 0 resetF (.stimulus s)) ++ (rxOfR run.2.1.chip m).map onMiso = ps.flatMap fun p => p.gets.map onMiso

/-- **One evaluation for each drawing, any sequence of them.** If the writes `ws` load the chip
`st`, and `hears` holds for it once the host has switched the machines of `mask` on, then the chip
hears every sequence of the pieces. -/
theorem hears_on_pins {ws : List (BitVec 7 × Word)} {st : ChipState} {m : Fin 3} {mask : Fin 16} {P : Nat} {G : List (List Nat)} {N : List Nat}
    {D : List Stop} {l : List Piece} (hb : Boots ws st) (h : hears P (switched st mask) m G N D l = true) : Hears l ws m mask := by
  intro vs xs ps s hv hx hp hl hs hin ht
  obtain ⟨A, ops, a1, a2, a3, a4, a5, a6, a7⟩ := session_run hb m vs mask hx hs
  have hsize : (withSync (UartTx.idlePads st.outputs) (UartTx.idlePads st.outputs) st).sms.size = numSM := (atRest_iff.mp hb.rest).1
  rw [show primed st m vs mask = vs.foldl (fun st v => push st m v) (switched st mask) from ready_eq m mask vs hsize] at a1
  generalize onClock ws vs.length = K at *
  generalize switched st mask = F at *
  generalize ws ++ txW m vs = w at *
  intro acts run hc
  obtain ⟨r1, r2⟩ := hears_stream h a2 a3 hv a1 (a6 ▸ hc) hp hl (by
    refine ((InTurn.later (k := K) (e := 0)).mp hin).mono fun p _ e _ hf c t ht => ?_
    have := hf c t ht
    simp only [extAt_later, ← Nat.add_assoc]
    exact this) (by rw [a4]; exact ht)
  refine ⟨(InTurn.later (k := K) (e := 0)).mpr (r1.mono fun p _ e he hf c t ht => ?_), a7.trans (by rw [r2, List.map_flatMap])⟩
  have ht' : t < p.clocks := Nat.lt_of_lt_of_le ht.2.2 (p.piece.d.start_le p.gap ht.1)
  show p.piece.d.Shown p.β c (outIn run.1 (K + e + t))
  rw [Nat.add_assoc, a5 _ (by omega)]
  exact hf c t ht

/-- `Hears` for drawings that take no words, where the host only reads and rests. -/
theorem Hears.reading {l : List Piece} {ws : List (BitVec 7 × Word)} {m : Fin 3} {mask : Fin 16} (h : Hears l ws m mask) (hl : ∀ x ∈ l, x.tx = [])
    {xs : List SpiAct} {ps : List Played} {s : List (Nat × BitVec 20)} (hx : xs.all (okAct m) = true) (hw : arrivals 3 xs = [])
    (hp : ∀ p ∈ ps, p.piece ∈ l) (hT : lengthOf ps = 3 + lasting xs) (hs : highUntil (onClock ws 0) s = true)
    (hin : InTurn (fun p e => p.piece.d.Fits p.gap p.β fun t => extAt s (e + t)) ps (onClock ws 0)) :
    let acts := bootThen ws mask xs
    let run := loopF (acts.flatMap SpiAct.wave) 0 resetF (.stimulus s)
    Clean ((absR run.2.1.chip).sm m) →
    InTurn (fun p e => p.piece.d.Shows p.gap p.β fun t => outIn run.1 (e + t)) ps (onClock ws 0) ∧
    readsOf (Reg.rxf m) acts (seesF acts 0 resetF (.stimulus s)) ++ (rxOfR run.2.1.chip m).map onMiso = ps.flatMap fun p => p.gets.map onMiso := by
  have h1 := h [] xs ps s (Nat.zero_le _) hx hp hT hs hin (by rw [hw]; exact InTime.none fun p hq => hl _ (hp p hq))
  rw [show ws ++ txW m [] = ws from List.append_nil ws] at h1
  exact h1

/-! ## Whether a waveform fits can be evaluated -/

/-- Whether a level fits a cell can be decided. -/
instance (β : Nat → Bool) (x : Cell) (v : Bool) : Decidable (x.Allows β v) :=
  match x with
  | .free => inferInstanceAs (Decidable True)
  | .low => inferInstanceAs (Decidable (v = false))
  | .high | .float => inferInstanceAs (Decidable (v = true))
  | .bit i inv => inferInstanceAs (Decidable (v = (β i ^^ inv)))

/-- Whether a clock is in a column can be decided. -/
instance (d : Drawing) (gap : Nat → Nat) (c t : Nat) : Decidable (d.At gap c t) := by unfold Drawing.At; infer_instance

/-- Whether the levels of all pins fit a column can be decided. -/
instance (d : Drawing) (β : Nat → Bool) (c : Nat) (v : BitVec 20) : Decidable (d.Allows β c v) := by unfold Drawing.Allows; infer_instance

/-- Whether something holds along the columns can be decided, if it can be in each clock. -/
instance alongs {Q : Nat → Nat → Prop} [∀ c t, Decidable (Q c t)] : (sg : List (Nat × Nat)) → (t : Nat) → Decidable (AlongC Q sg t)
  | [], _ => .isTrue trivial
  | x :: sg, t =>
      have := alongs (Q := Q) sg (t + x.1)
      decidable_of_iff ((∀ j ∈ List.range' t x.1, Q x.2 j) ∧ AlongC Q sg (t + x.1)) (and_congr
        ⟨fun h j h1 h2 => h j (List.mem_range'_1.mpr ⟨h1, h2⟩), fun h j hj => h j (List.mem_range'_1.mp hj).1 (List.mem_range'_1.mp hj).2⟩ Iff.rfl)

end Wave
