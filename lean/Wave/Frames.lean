import Wave.Home
import Wave.Pins

/-!
# Successive frames

`Drawing.sound` is about one frame from reset. A host sends many, whenever it likes, and puts the
next word into the FIFO while the machine is still busy with the last one. `Drawing.again` is one
more evaluation of the same drawing. It starts from every state in which the program can be when it
waits at its `pull` (`Home`), with every level in the synchronizer, and checks that the frame is as
drawn and that it ends in such a state. Then the next frame can follow. `Drawing.Again.stream` is
the theorem for any number of them. It says when each frame starts, that it's as drawn until the
next one begins or the run ends, that the pins rest in between, and which words have come in.

A program is back at its `pull` before its drawing is over, because the last cells are pins at rest
and a program does nothing for those. So the evaluation takes only the first `T` clocks and compares
the pins at their end with all that is left of the drawing. They stay as they are until the next
frame moves them.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs Rtl.Chip

/-! ## The check -/

/-- In column `c` every output is at its level of the first column, which depends on no bit of the
payload, or its level does not matter. -/
def Drawing.restsAt (d : Drawing) (c : Nat) : Bool :=
  d.lines.all fun l => decide (l.side = .hears ∨ l.cell c = .free ∨ l.cell c = l.cell 0 ∧ (l.cell c).below 0 = true)

/-- A column at rest is as drawn when the first column is, whatever the payloads are. -/
theorem Drawing.restsAt_shown {d : Drawing} {c : Nat} (h : d.restsAt c = true) {β β' : Nat → Bool} {o : ChipOut} (hs : d.Shown β' 0 o) : d.Shown β c o := by
  intro l hl hne
  have h2 := hs l hl hne
  rcases of_decide_eq_true (List.all_eq_true.mp h l hl) with h1 | h1 | ⟨h1, h3⟩
  · exact absurd h1 hne
  · rw [h1]; trivial
  · rw [← h1] at h2
    cases hx : l.cell c with
    | bit i inv => rw [hx] at h3; simp [Cell.below] at h3
    | _ => rw [hx] at h2; exact h2

/-- In column `c` every output has the same cell as in the first column. -/
def Drawing.still (d : Drawing) (c : Nat) : Bool := d.lines.all fun l => decide (l.side = .hears ∨ l.cell c = l.cell 0)

/-- The clocks of the drawing before the first edge: the first column, and those behind it in which
the outputs stay as they are. -/
def Drawing.quiet (d : Drawing) : Nat := d.start (fun _ => 0) ((List.range d.width).takeWhile d.still).length

/-- For how many clocks of the next frame the levels of column `c` stay: for one, because the
outputs are registers, and until the first edge if `c` is at rest. -/
def Drawing.kept (d : Drawing) (c : Nat) : Nat := if d.restsAt c then d.quiet else 1

/-- Outputs that are as drawn in a column that is `still` are also as drawn in the first one. -/
theorem Drawing.still_shown {d : Drawing} {c : Nat} (h : d.still c = true) {β : Nat → Bool} {o : ChipOut} (hs : d.Shown β c o) : d.Shown β 0 o := by
  intro l hl hne
  have h2 := hs l hl hne
  rwa [(of_decide_eq_true (List.all_eq_true.mp h l hl)).resolve_left hne] at h2

/-- A clock before the first edge lies in a column like the first one. -/
theorem Drawing.quiet_spec {d : Drawing} {t : Nat} (ht : t < d.quiet) : ∃ c, d.At (fun _ => 0) c t ∧ d.still c = true := by
  have key : ∀ n, t < d.start (fun _ => 0) n → ∃ c, c < n ∧ d.start (fun _ => 0) c ≤ t ∧ t < d.start (fun _ => 0) (c + 1) := by
    intro n
    induction n with
    | zero => intro h; exact absurd h (Nat.not_lt_zero t)
    | succ n ih =>
        intro h
        by_cases h1 : t < d.start (fun _ => 0) n
        · obtain ⟨c, h2, h3⟩ := ih h1; exact ⟨c, by omega, h3⟩
        · exact ⟨n, Nat.lt_succ_self n, by omega, h⟩
  obtain ⟨c, h1, h2, h3⟩ := key _ ht
  have h4 : ((List.range d.width).takeWhile d.still)[c] = c := by
    have := (List.takeWhile_prefix (l := List.range d.width) d.still).getElem h1
    rw [this, List.getElem_range]
  have h5 := List.all_eq_true.mp (List.all_takeWhile (l := List.range d.width) (p := d.still)) _ (List.getElem_mem h1)
  rw [h4] at h5
  exact ⟨c, ⟨Nat.lt_of_lt_of_le h1 (by simpa using (List.takeWhile_prefix (l := List.range d.width) d.still).length_le), h2, h3⟩, h5⟩

/-- What `Drawing.again` says when it passes. -/
structure Drawing.Again (d : Drawing) (P : Nat) (F : ChipState) (m : Fin 3) (G : List (List Nat)) (T : Nat) (f : Nat → Level) (rx : List (Nat → Level)) :
    Prop where
  waits : Waits F m G P
  width : 0 < d.width
  unit : 0 < d.unit
  pos : 0 < T
  short : T ≤ d.clocks fun _ => 0
  possible : d.possible = true
  ok : ∀ c, c < d.width → d.okAt P c = true
  word : allBelow P f = true
  got : ∀ g ∈ rx, allBelow P g = true
  runs : ∃ K c, d.bitsFrom (P + G.length + 40) (upTo T (d.segments fun _ => 0)) = K ∧
    runRows (ones (K + 1)) F (program F) (d.rowsFrom (ones (K + 1)) (P + G.length + 40) (upTo T (d.segments fun _ => 0)))
      ((homeL (ones (K + 1)) F m G P).act (some (.push m (spread (ones (K + 1)) 32 f)))) = some c ∧
    homeOK (ones (K + 1)) F m G c = true ∧
    (∀ k, k < d.width → T < d.start (fun _ => 0) (k + 1) → (c.outs (ones (K + 1)) F ^^^ spread (ones (K + 1)) 23 (look (d.demandsAt k))) &&&
      rep (ones (K + 1)) (maskOf (d.demandsAt k)) = 0) ∧
    ((c.mach m).tx = [] ∧ (c.mach m).rx = rx.map (spread (ones (K + 1)) 32) ∧ (c.mach m).txStall = false ∧ (c.mach m).rxStall = false)

/-- If `Drawing.again` passes, everything in `Drawing.Again` is true. -/
theorem Drawing.again_spec {d : Drawing} {P : Nat} {F : ChipState} {m : Fin 3} {G : List (List Nat)} {T : Nat} {f : Nat → Level} {rx : List (Nat → Level)}
    (h : d.again P F m G T f rx = true) : d.Again P F m G T f rx := by
  unfold Drawing.again at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, force_eq, forceSpine_eq, everyLane_eq, Drawing.rowsFast_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨waits_spec h1, h2, h3, h4, h5, h6, fun c hc => List.all_eq_true.mp h7 c (List.mem_range.mpr hc), h8, List.all_eq_true.mp h9,
    d.bitsFrom (P + G.length + 40) (upTo T (d.segments fun _ => 0)), ?_⟩
  split at h10
  · exact absurd h10 (by simp)
  · rename_i cs hc
    obtain ⟨c, h11, h12⟩ := runMarked_plain hc
    have h13 := List.all_eq_true.mp h10 c h11
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h13
    obtain ⟨⟨h14, h15⟩, h16⟩ := h13
    refine ⟨c, rfl, h12, h14, fun k hk hT => ?_, h16⟩
    rw [Drawing.staysAt, force_eq] at h15
    have h17 := List.all_eq_true.mp h15 k (List.mem_range.mpr hk)
    rw [Bool.or_eq_true, decide_eq_true_eq, normList_eq level_norm, decide_eq_true_eq] at h17
    exact h17.resolve_left (by omega)

/-! ## One frame -/

/-- Words go into the TX FIFO of the machine as long as there is room. -/
theorem pushes_like {F : ChipState} {m : Fin 3} (h : F.sms.size = 3) (sh : Shared) (s1 s2 : BitVec 20) : ∀ (vs : List Word) (s : SMState),
    s.tx.data.length + vs.length ≤ fifoDepth →
    vs.foldl (fun st v => push st m v) (like F m s sh s1 s2) = like F m { s with tx := ⟨s.tx.data ++ vs⟩ } sh s1 s2
  | [], s, _ => by rw [List.foldl_nil, List.append_nil]
  | v :: vs, s, hl => by
      rw [List.length_cons] at hl
      have e : (Wave.like F m s sh s1 s2).sm m = s := by rw [sm_like h, ite_eq_left rfl]
      have h1 : push (Wave.like F m s sh s1 s2) m v = Wave.like F m { s with tx := s.tx.push v } sh s1 s2 := by
        rw [push_eq, e, ite_eq_right (by simp only [Fifo.isFull, decide_eq_true_eq]; omega)]
        exact like_like s _ sh sh s1 s2 s1 s2
      rw [List.foldl_cons, h1, pushes_like h sh s1 s2 vs _ (by simp only [Fifo.push, List.length_append, List.length_cons, List.length_nil]; omega)]
      simp only [Fifo.push, List.append_assoc, List.cons_append, List.nil_append]

/-- The pads beside a stimulus. -/
def padOf (sched : List (Nat × BitVec 20)) (t : Nat) (o : ChipOut) : BitVec 20 := ((Env.stimulus sched).pads t o).1

/-- The chip without a host, clock by clock. -/
def alone (st : ChipState) (sched : List (Nat × BitVec 20)) (t : Nat) : ChipState := ((World.mk st (.stimulus sched) .idle).run t).2.st

/-- The chips of `alone` are a run without a host. -/
theorem alone_runs (st : ChipState) (sched : List (Nat × BitVec 20)) (n : Nat) : Runs (alone st sched) (fun _ => none) (padOf sched) n := by
  have key : ∀ j, ((World.mk st (.stimulus sched) .idle).run j).2 = ⟨alone st sched j, .stimulus sched, .idle⟩ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
        have e : ((World.mk st (.stimulus sched) .idle).run (j + 1)).2 = (((World.mk st (.stimulus sched) .idle).run j).2.next j).2 := rfl
        have e' : alone st sched (j + 1) = (((World.mk st (.stimulus sched) .idle).run j).2.next j).2.st := rfl
        rw [e', e, ih]
        rfl
  intro j _
  have e : alone st sched (j + 1) = (((World.mk st (.stimulus sched) .idle).run j).2.next j).2.st := rfl
  rw [e, key]; rfl

/-- Two chips that are `F` but for their machine `m` show the same if their pins are the same. -/
theorem Of.outputs {F A B : ChipState} {m : Fin 3} (hA : Of F m A) (hB : Of F m B) (h : A.shared = B.shared) : A.outputs = B.outputs := by
  rw [hA.eq, hB.eq, h]; rfl

/-- The words that the host writes from clock `e` on, with the clocks counted from there. -/
theorem sent_from (ops : Nat → Option HostOp) (e n : Nat) : sent (fun j => ops (e + j)) 0 n = sent ops e n := by
  simp only [sent, List.range'_eq_map_range, List.flatMap_map, Nat.zero_add]

/-- The words that the host takes from clock `e` on, with the clocks counted from there. -/
theorem taken_from (m : Fin 3) (A : Nat → ChipState) (ops : Nat → Option HostOp) (e n : Nat) :
    taken m (fun j => A (e + j)) (fun j => ops (e + j)) 0 n = taken m A ops e n := by
  simp only [taken, List.range'_eq_map_range, List.flatMap_map, Nat.zero_add]

section Frame

variable {d : Drawing} {P : Nat} {F : ChipState} {m : Fin 3} {G : List (List Nat)} {T : Nat} {f : Nat → Level} {rx : List (Nat → Level)}
  (h : d.Again P F m G T f rx)
include h

/-- A frame from a machine at home, when the host sends nothing but its word. -/
theorem Drawing.Again.run {s : SMState} {sh : Shared} (hh : Home F m G P s sh) (s1 s2 : BitVec 20) (β : Nat → Bool) {sched : List (Nat × BitVec 20)}
    (hin : ∀ c t, d.At (fun _ => 0) c t → t < T → d.Allows β c (extAt sched t)) :
    ∃ b : SMState, Similar s b ∧ b.tx.data = [wordOf β 32 f] ∧ b.rx.data = [] ∧ b.divCount = 0 ∧ b.execPending = none ∧ b.hostExec = false ∧
      Home F m G P b sh ∧
      let B := alone (like F m b sh s1 s2) sched
      (∀ c t, d.At (fun _ => 0) c t → d.Shown β c (B (min t T)).outputs) ∧ Home F m G P ((B T).sm m) (B T).shared ∧ ((B T).sm m).divCount = 0 ∧
        ((B T).sm m).tx.data = [] ∧ ((B T).sm m).rx.data = rx.map (wordOf β 32) ∧ ((B T).sm m).txStall = false ∧ ((B T).sm m).rxStall = false := by
  obtain ⟨βh, h1, h2⟩ := hh
  have hF := h.waits.solo.size
  have hw := allBelow_spec h.word
  -- the bits of the payload, of the family and of the synchronizer
  let β1 : Nat → Bool := fun i => if i < P then β i else if i < P + G.length then βh i else
    if i < P + G.length + 20 then s1.getLsbD (i - (P + G.length)) else s2.getLsbD (i - (P + G.length + 20))
  have e1 : ∀ i, i < P → β1 i = β i := fun i hi => by simp only [β1, hi, ite_true]
  let b : SMState := { homeS F m G P βh with tx := ⟨(homeS F m G P βh).tx.data ++ [wordOf β 32 f]⟩ }
  have hb : (homeS F m G P βh).tx.data = [] := h.waits.tx
  have start : ∀ K, P + G.length + 40 ≤ K → ∀ β' : Nat → Bool, (∀ i, i < P + G.length + 40 → β' i = β1 i) →
      ((homeL (ones (K + 1)) F m G P).act (some (.push m (spread (ones (K + 1)) 32 f)))).mix F (lanes β' K) = like F m b sh s1 s2 := by
    intro K hK β' hβ
    obtain ⟨c1, c2⟩ := home_congr (F := F) (m := m) (G := G) (P := P) (β := βh) (β' := β') fun j hj => by
      rw [hβ _ (by omega)]
      simp only [β1]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have c3 : (wordOf β' 20 fun i => .bit (P + G.length + i) false) = s1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_wordOf _ _ hi]
      simp only [Level.at, Bool.xor_false]
      rw [hβ _ (by omega)]
      simp only [β1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    have c4 : (wordOf β' 20 fun i => .bit (P + G.length + 20 + i) false) = s2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_wordOf _ _ hi]
      simp only [Level.at, Bool.xor_false]
      rw [hβ _ (by omega)]
      simp only [β1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have c5 : wordOf β' 32 f = wordOf β 32 f := wordOf_congr (fun i hi => (hβ i (by omega)).trans (e1 i hi)) hw
    rw [push_mix, homeL_mix hF hK, mix_spread β' (by decide) fun i hi => Level.below_mono (by omega) (hw i hi), c1, c2, c3, c4, c5, ← h2]
    exact pushes_like hF sh s1 s2 [wordOf β 32 f] (homeS F m G P βh) (by rw [hb]; simp [fifoDepth])
  obtain ⟨K, c, hK, hc, g1, g6, g2, g3, g4, g5⟩ := h.runs
  have hPK : P + G.length + 40 ≤ K := hK ▸ d.le_bitsFrom _ _
  obtain ⟨r1, β', hβ, r2⟩ := Drawing.rows_sound (fun x hx => by
      obtain ⟨y, hy, e⟩ := mem_upTo hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
      rw [e]
      exact Drawing.okAt_mono (by omega) (h.ok c (List.mem_range.mp hc))) hK hc β1 (sched := sched)
    ((alongC_upTo _ _ _).mpr ((alongC_segments d _).mpr fun c t ht hT =>
      d.allows_congr (h.ok c ht.1) e1 (hin c t ht (by rwa [Nat.zero_add] at hT))))
    (w := ⟨like F m b sh s1 s2, .stimulus sched, .idle⟩) fun β' hβ => by rw [start K hPK β' hβ]
  rw [d.total_upTo _ _ T P _ (by rw [Drawing.total_rows]; exact h.short)] at r2
  have r1 := (alongC_segments d _).mp ((alongC_upTo _ _ _).mp r1)
  obtain ⟨k1, k2⟩ := homeOK_home (lanes_odd β' K) g1 P
  have r2 : alone (like F m b sh s1 s2) sched T = c.mix F (lanes β' K) := congrArg World.st r2
  refine ⟨b, h1, by show (homeS F m G P βh).tx.data ++ _ = _; rw [hb]; rfl, h.waits.rx, h.waits.phase, h.waits.pending, h.waits.host, ⟨βh, rfl, h2⟩, ?_⟩
  simp only [r2, mach_mix]
  refine ⟨fun k t ht => ?_, k1, k2.trans h.waits.phase, ?_, ?_, g4, g5⟩
  · by_cases hT : t < T
    · rw [Nat.min_eq_left (Nat.le_of_lt hT)]
      exact d.shown_congr (h.ok k ht.1) e1 (r1 k t ht (by rwa [Nat.zero_add]))
    · -- the pins at the end are those of the columns that are left
      have g := congrArg (Wave.mix 23 (lanes β' K)) (g6 k ht.1 (Nat.lt_of_le_of_lt (Nat.not_lt.mp hT) ht.2.2))
      rw [and_rep_mix (lanes_odd β' K) (by decide), mix_xor, outs_mix (lanes_odd β' K), mix_zero, ← r2] at g
      rw [Nat.min_eq_right (Nat.not_lt.mp hT)]
      exact d.shown_congr (h.ok k ht.1) (fun i hi => (hβ i (by omega)).trans (e1 i hi)) fun l hl hs =>
        d.column_shown (Nat.le_trans (by omega) hPK) (h.ok k ht.1) g _ (d.mem_outsAt hl hs k)
  · show (c.mach m).tx.map _ = []
    rw [g2]; rfl
  · show (c.mach m).rx.map _ = _
    rw [g3, List.map_map]
    apply List.map_congr_left
    intro g hg
    have hb := allBelow_spec (h.got g hg)
    rw [Function.comp, mix_spread β' (by decide) fun i hi => Level.below_mono (by omega) (hb i hi)]
    exact wordOf_congr (fun i hi => (hβ i (by omega)).trans (e1 i hi)) hb

/-- A machine at home rests at the levels of the first column, whatever the next payload is. -/
theorem Drawing.Again.rests {A : ChipState} (hA : Of F m A) (hh : Home F m G P (A.sm m) A.shared) (β : Nat → Bool) :
    d.Shown β 0 A.outputs := by
  obtain ⟨sched, -, hf⟩ := Drawing.exists_input h.possible (fun _ => 0) β 0
  simp only [Nat.zero_add] at hf
  obtain ⟨b, -, -, -, -, -, -, -, h1, -⟩ := h.run hh A.sync1 A.sync2 β fun c t ht _ => hf c t ht
  have e : A.outputs = (alone (like F m b A.shared A.sync1 A.sync2) sched 0).outputs := by
    conv => lhs; rw [hA.eq]
    rfl
  rw [e]
  refine h1 0 0 ⟨h.width, Nat.le_refl _, ?_⟩
  have h2 : d.unit ≤ d.start (fun _ => 0) (0 + 1) := by simp only [Drawing.start, Drawing.len]; omega
  exact Nat.lt_of_lt_of_le h.unit h2

/-- **A frame beside its host.** The machine is at home and finds the word of the payload `β`. Then
the frame is as drawn, whatever the host does to the FIFOs in the meantime as long as nothing is
lost, and the machine is at home again after `T` clocks, with the words behind it that have not had
their turn. What is left of the drawing by then is at the pins in this clock. -/
theorem Drawing.Again.frame {A : Nat → ChipState} {ops : Nat → Option HostOp} {sched : List (Nat × BitVec 20)} {e : Nat}
    (hA : Runs (fun j => A (e + j)) (fun j => ops (e + j)) (fun j => padOf sched (e + j)) T)
    (ho : ∀ j, j < T → fair m (ops (e + j)) = true) (h0 : Of F m (A e)) (hh : Home F m G P ((A e).sm m) (A e).shared)
    (hd : ((A e).sm m).divCount = 0) {β : Nat → Bool} {q : List Word} (ht : ((A e).sm m).tx.data = wordOf β 32 f :: q)
    (hin : ∀ c t, d.At (fun _ => 0) c t → t < T → d.Allows β c (extAt sched (e + t))) (hc : Clean ((A (e + T)).sm m)) :
    (∀ c t, d.At (fun _ => 0) c t → d.Shown β c (A (e + min t T)).outputs) ∧ Home F m G P ((A (e + T)).sm m) (A (e + T)).shared ∧
      ((A (e + T)).sm m).divCount = 0 ∧ ((A (e + T)).sm m).tx.data = q ++ sent ops e T ∧
      taken m A ops e T ++ ((A (e + T)).sm m).rx.data = ((A e).sm m).rx.data ++ rx.map (wordOf β 32) := by
  have hT : 0 < T := h.pos
  have hF := h.waits.solo
  obtain ⟨b, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h.run hh (A e).sync1 (A e).sync2 β (sched := sched.map fun x => (x.1 - e, x.2))
    (fun c t ht hT => by have := hin c t ht hT; simp only [extAt_later]; exact this)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := b8
  -- the same run from a machine that has the OSR of `A`
  let b' : SMState := { b with osr := ((A e).sm m).osr, osrCnt := ((A e).sm m).osrCnt }
  let W := alone (like F m b (A e).shared (A e).sync1 (A e).sync2) (sched.map fun x => (x.1 - e, x.2))
  let B : Nat → ChipState := fun j => if j = 0 then like F m b' (A e).shared (A e).sync1 (A e).sync2 else W j
  have hB : Runs B (fun _ => none) (fun j => padOf sched (e + j)) T := by
    intro j _
    have hp : ∀ o, padOf (sched.map fun x => (x.1 - e, x.2)) j o = padOf sched (e + j) o := fun o => by
      have := congrArg Prod.fst (pads_later e (.stimulus sched) j o)
      exact this
    have h1 : W (j + 1) = ((W j).step (padOf sched (e + j) (W j).outputs) none).1 := by
      rw [← hp]; exact alone_runs _ _ (j + 1) j (Nat.lt_succ_self j)
    show (if j + 1 = 0 then _ else W (j + 1)) = _
    rw [ite_eq_right (Nat.succ_ne_zero j), h1]
    by_cases hj0 : j = 0
    · subst hj0
      exact (h.waits.step_osr b7 (by rw [b2]; simp) b4 b6 _ _ _ _ _).symm
    · simp only [B, hj0, ite_false]
  have hB0 : Of F m (B 0) := Of.like hF (A e).shared (A e).sync1 (A e).sync2 (s := b') b6
  have hBT : B T = W T := ite_eq_right (by omega)
  have hBs : (B 0).sm m = b' := by
    show (like F m b' (A e).shared (A e).sync1 (A e).sync2).sm m = b'
    rw [sm_like hF.size, ite_eq_left rfl]
  have f0 : Follows q ((A e).sm m).rx.data [] ((A e).sm m) b' := by
    have h2 := b1
    unfold Similar at h2
    rw [show ((A e).sm m).divCount = b.divCount from hd.trans b4.symm] at h2
    exact ⟨h2, by rw [ht, show b'.tx.data = _ from b2]; rfl, by rw [show b'.rx.data = _ from b3, List.append_nil]; rfl⟩
  have key := Runs.follows hF h.waits.autopull h.waits.plain hA hB ho h0 hB0 hc (by rw [hBT]; exact c6) (by rw [hBT]; exact c7)
    (by rw [hBs]; exact f0) (by rw [hBs]; exact b5) ⟨rfl, rfl, rfl⟩
  have oA : ∀ j, j ≤ T → (A (e + j)).outputs = (W j).outputs := fun j hj => by
    rw [(hA.of hF ho h0 j hj).outputs (hB.of hF (fun _ _ => rfl) hB0 j hj) (key j hj).2.2.1]
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · simp only [B, hj0, ite_false]
  obtain ⟨⟨k1, k2, k3⟩, -, k4, -, -⟩ := key T (Nat.le_refl _)
  rw [hBT] at k1 k2 k3 k4
  rw [show ((W T).sm m).tx.data = [] from c4, sent_from] at k2
  rw [show ((W T).sm m).rx.data = _ from c5, taken_from] at k3
  have k1 : (A (e + T)).sm m = { (W T).sm m with
    tx := ((A (e + T)).sm m).tx, rx := ((A (e + T)).sm m).rx, stalled := ((A (e + T)).sm m).stalled, txOver := ((A (e + T)).sm m).txOver
    rxUnder := ((A (e + T)).sm m).rxUnder, rxStall := ((A (e + T)).sm m).rxStall, txStall := ((A (e + T)).sm m).txStall } := k1
  have e1 : ((A (e + T)).sm m).osr = ((W T).sm m).osr := by rw [k1]
  have e2 : ((A (e + T)).sm m).osrCnt = ((W T).sm m).osrCnt := by rw [k1]
  have e3 : ((A (e + T)).sm m).divCount = ((W T).sm m).divCount := by rw [k1]
  refine ⟨fun c t ht => ?_, ?_, e3.trans c3, by simpa using k2, by simpa using k3⟩
  · rw [oA _ (Nat.min_le_right t T)]
    exact c1 c t ht
  · obtain ⟨βe, s1, s2⟩ := c2
    refine ⟨βe, Similar.trans ?_ s1, k4.trans s2⟩
    show (A (e + T)).sm m = _
    rw [e1, e2, e3]
    exact k1

end Frame

/-! ## Waiting for a word -/

/-- A part of a run is a run. -/
theorem Runs.from {A : Nat → ChipState} {ops : Nat → Option HostOp} {pad : Nat → ChipOut → BitVec 20} {N : Nat} (h : Runs A ops pad N) (e n : Nat)
    (hn : e + n ≤ N) : Runs (fun j => A (e + j)) (fun j => ops (e + j)) (fun j => pad (e + j)) n := fun j hj => h (e + j) (by omega)

/-- A machine that waits for a word stays at home and moves no pin, as long as no word is there in
the clocks in which it looks. -/
theorem Waits.wait {F : ChipState} {m : Fin 3} {G : List (List Nat)} {P : Nat} (w : Waits F m G P) {A : Nat → ChipState} {ops : Nat → Option HostOp}
    {pad : Nat → ChipOut → BitVec 20} {e n : Nat} (hA : Runs (fun j => A (e + j)) (fun j => ops (e + j)) pad n)
    (ho : ∀ j, j < n → fair m (ops (e + j)) = true) (h0 : Of F m (A e)) (hh : Home F m G P ((A e).sm m) (A e).shared)
    (hd : ((A e).sm m).divCount = 0) (hc : Clean ((A (e + n)).sm m))
    (hq : ∀ j, j < n → (F.cfg m).div ∣ j → ((A e).sm m).tx.data ++ sent ops e j = []) : ∀ j, j ≤ n →
    Home F m G P ((A (e + j)).sm m) (A (e + j)).shared ∧ ((F.cfg m).div ∣ j → ((A (e + j)).sm m).divCount = 0) ∧
      ((A (e + j)).sm m).tx.data = ((A e).sm m).tx.data ++ sent ops e j ∧
      taken m A ops e j ++ ((A (e + j)).sm m).rx.data = ((A e).sm m).rx.data ∧ (A (e + j)).shared = (A e).shared := by
  have key : ∀ j, j ≤ n → Home F m G P ((A (e + j)).sm m) (A (e + j)).shared ∧
      (((A (e + j)).sm m).divCount < (F.cfg m).div ∧ (F.cfg m).div ∣ j + ((A (e + j)).sm m).divCount) ∧
      ((A (e + j)).sm m).tx.data = ((A e).sm m).tx.data ++ sent ops e j ∧
      taken m A ops e j ++ ((A (e + j)).sm m).rx.data = ((A e).sm m).rx.data ∧ (A (e + j)).shared = (A e).shared := by
    intro j
    induction j with
    | zero =>
        intro _
        exact ⟨hh, by rw [Nat.add_zero, hd]; exact ⟨w.div, Nat.dvd_zero _⟩, by simp [sent], by simp [taken], rfl⟩
    | succ j ih =>
        intro hj
        obtain ⟨i1, ⟨i2, i3⟩, i4, i5, i6⟩ := ih (by omega)
        have o : Of F m (A (e + j)) := hA.of w.solo ho h0 j (by omega)
        obtain ⟨-, t1, -, -⟩ := o.step w.solo (pad j (A (e + j)).outputs) (ho j hj)
        have hc1 : Clean ((A (e + (j + 1))).sm m) := hA.clean w.solo ho h0 hc (n - (j + 1)) (j + 1) (by omega)
        have e1 : A (e + (j + 1)) = ((A (e + j)).step (pad j (A (e + j)).outputs) (ops (e + j))).1 := hA j hj
        have t2 := congrArg Prod.fst t1
        have t3 := congrArg Prod.snd t1
        simp only at t2 t3
        obtain ⟨r1, r2, r3, r4⟩ := i1.rest w (fun hz => by rw [i4]; exact hq j hj (by rwa [hz, Nat.add_zero] at i3)) (A (e + j)).pinsView (ops (e + j))
        rw [e1, t2] at hc1
        obtain ⟨r5, r6⟩ := r4 hc1
        rw [e1, t2, t3, r2, sent_succ, taken_succ, r3, r5, i4, List.append_assoc, List.append_assoc, r6]
        refine ⟨r1, ?_, rfl, i5, i6⟩
        have := w.div
        split
        · rename_i hz
          rw [hz, Nat.add_zero] at i3
          exact ⟨by omega, by rw [show j + 1 + ((F.cfg m).div - 1) = j + (F.cfg m).div by omega]; exact Nat.dvd_add i3 (Nat.dvd_refl _)⟩
        · exact ⟨by omega, by rw [show j + 1 + (((A (e + j)).sm m).divCount - 1) = j + ((A (e + j)).sm m).divCount by omega]; exact i3⟩
  intro j hj
  obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := key j hj
  exact ⟨k1, fun hd => Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right hd).mp k3) k2, k4⟩

/-! ## When the frames begin -/

/-- When a machine that is ready from clock `e` on and looks for a word every `div` clocks finds one
that is there from clock `a` on. -/
def looks (div e a : Nat) : Nat := e + (a - e + (div - 1)) / div * div

/-- What `looks` says: it is a clock in which the machine looks, the word is there, and it was not
there in any such clock before. -/
theorem looks_spec {div : Nat} (h : 0 < div) (e a : Nat) :
    ∃ r, looks div e a = e + r ∧ div ∣ r ∧ a ≤ e + r ∧ ∀ j, j < r → div ∣ j → e + j < a := by
  have h1 := Nat.div_add_mod (a - e + (div - 1)) div
  have h2 := Nat.mod_lt (a - e + (div - 1)) h
  rw [Nat.mul_comm] at h1
  refine ⟨(a - e + (div - 1)) / div * div, rfl, Nat.dvd_mul_left _ _, by omega, ?_⟩
  rintro j hj ⟨u, rfl⟩
  have h3 : u + 1 ≤ (a - e + (div - 1)) / div := Nat.lt_of_mul_lt_mul_left (a := div) (by rwa [Nat.mul_comm div ((a - e + (div - 1)) / div)])
  have h4 := Nat.mul_le_mul_right div h3
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm u] at h4
  omega

/-- The clock from which on the machine is ready for word `i`, when word `j` is there from clock
`a j` on and a frame lasts `T` clocks. -/
def readyAt (T div : Nat) (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => looks div (readyAt T div a i) (a i) + T

/-- The clock in which frame `i` begins. -/
def frameAt (T div : Nat) (a : Nat → Nat) (i : Nat) : Nat := looks div (readyAt T div a i) (a i)

/-- The machine is ready for a later word later. -/
theorem readyAt_mono {T div : Nat} (h : 0 < div) (a : Nat → Nat) {i j : Nat} (hij : i ≤ j) : readyAt T div a i ≤ readyAt T div a j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
      obtain ⟨r, h1, -⟩ := looks_spec h (readyAt T div a j) (a j)
      show _ ≤ looks div (readyAt T div a j) (a j) + T
      omega

/-- A machine that is ready when its word comes finds it less than `div` clocks later. -/
theorem looks_lt {div : Nat} (h : 0 < div) {e a : Nat} (he : e ≤ a) : looks div e a < a + div := by
  have := Nat.div_mul_le_self (a - e + (div - 1)) div
  unfold looks
  omega

/-- **Frames are apart if their words are.** If each word comes at least `n` clocks after the one
before, then each frame begins at least `looks div T (n + 1 - div)` clocks after the one before.
That is the first clock from `T` on in which the machine looks, but for those before `n + 1 - div`:
a frame begins less than `div` clocks after its word has come, unless the machine was still busy,
and with frames of up to `n - div` clocks it never is. -/
theorem frameAt_apart {T div n l : Nat} (h : 0 < div) {a : Nat → Nat} (ha : ∀ i, i + 1 < l → a i + n ≤ a (i + 1)) {i : Nat} (hi : i + 1 < l) :
    frameAt T div a i + looks div T (n + 1 - div) ≤ frameAt T div a (i + 1) := by
  show _ ≤ looks div (frameAt T div a i + T) (a (i + 1))
  by_cases hT : T + div ≤ n
  · have soon : ∀ j, j ≤ i → frameAt T div a j < a j + div := fun j hj => by
      induction j with
      | zero => exact looks_lt h (Nat.zero_le _)
      | succ j ih =>
          have h1 := ih (by omega)
          have h2 := ha j (by omega)
          exact looks_lt h (show frameAt T div a j + T ≤ a (j + 1) by omega)
    have h1 := soon i (Nat.le_refl _)
    have h2 := ha i hi
    have h3 := Nat.mul_le_mul_right div (Nat.div_le_div_right (c := div) (show n + 1 - div - T + (div - 1) ≤ a (i + 1) - (frameAt T div a i + T) + (div - 1) by omega))
    unfold looks
    omega
  · have h1 : (n + 1 - div - T + (div - 1)) / div = 0 := Nat.div_eq_of_lt (by omega)
    unfold looks
    rw [h1]
    omega

/-- The words that the host writes in the first `n` clocks, each with the clock from which on the
machine can see it. -/
def arriving (ops : Nat → Option HostOp) (n : Nat) : List (Nat × Word) := (List.range' 0 n).flatMap fun t => (put (ops t)).map fun v => (t + 1, v)

/-- Without their clocks, the words of `arriving` are the words that the host writes. -/
theorem arriving_words (ops : Nat → Option HostOp) (n : Nat) : (arriving ops n).map (·.2) = sent ops 0 n := by
  simp only [arriving, sent, List.map_flatMap, List.map_map, Function.comp_def, List.map_id']

/-- Word `i` is in the first `t` clocks if it is there from clock `t` on, and otherwise it is
not. -/
theorem arriving_split {ops : Nat → Option HostOp} {N i a : Nat} {v : Word} (h : (arriving ops N)[i]? = some (a, v)) {t : Nat} (ht : t ≤ N) :
    (t < a → (sent ops 0 t).length ≤ i) ∧ (a ≤ t → (sent ops 0 t)[i]? = some v) := by
  obtain ⟨u, rfl⟩ : ∃ u, N = t + u := ⟨N - t, by omega⟩
  have e : arriving ops (t + u) = arriving ops t ++ (List.range' (0 + t) u).flatMap fun t => (put (ops t)).map fun v => (t + 1, v) := by
    rw [arriving, ← List.range'_append_1, List.flatMap_append]; rfl
  rw [e] at h
  have hl : (sent ops 0 t).length = (arriving ops t).length := by rw [← arriving_words, List.length_map]
  rw [hl, ← arriving_words, List.getElem?_map]
  by_cases hi : i < (arriving ops t).length
  · rw [List.getElem?_append_left hi] at h
    have h1 := List.mem_of_getElem? h
    simp only [arriving, List.mem_flatMap, List.mem_map, List.mem_range'_1] at h1
    obtain ⟨t', h2, v', -, h3⟩ := h1
    have h4 : t' + 1 = a := congrArg Prod.fst h3
    exact ⟨fun _ => by omega, fun _ => by rw [h]; rfl⟩
  · rw [List.getElem?_append_right (by omega)] at h
    have h1 := List.mem_of_getElem? h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at h1
    obtain ⟨t', h2, v', -, h3⟩ := h1
    have h4 : t' + 1 = a := congrArg Prod.fst h3
    exact ⟨fun _ => by omega, fun _ => by omega⟩

/-! ## Any number of frames -/

/-- **Frame after frame, on the model.** The chip `A` starts at home with empty FIFOs, and for `N`
clocks the host writes words for machine `m`, reads its RX FIFO or reads other registers, in any
clocks (`ho`). The words are those of the payloads `βs`, and word `i` is there from clock `a i` on
(`hw`). Nothing was lost, as the debug flags say at the end (`hc`), the first `T` clocks of the last
frame are over by then (`hend`), and the input fits the drawing in the first `T` clocks of every
frame (`hin`). Then every frame is as drawn from `frameAt … i` on, in all clocks of the drawing up
to clock `N` until the next frame begins, or until the first edge of the next frame where the
outputs are at rest (`restsAt`); in all clocks up to `N` that are not among the first `T` of a frame
the pins are at the levels of the first column; and the words that the host has read, with those
that are still in the FIFO, are the words of the frames in order. -/
theorem Drawing.Again.stream {d : Drawing} {P : Nat} {F : ChipState} {m : Fin 3} {G : List (List Nat)} {T : Nat} {f : Nat → Level}
    {rx : List (Nat → Level)} (h : d.Again P F m G T f rx) {A : Nat → ChipState} {ops : Nat → Option HostOp} {sched : List (Nat × BitVec 20)} {N : Nat}
    (hA : Runs A ops (padOf sched) N) (ho : ∀ t, t < N → fair m (ops t) = true) (h0 : Of F m (A 0)) (hh : Home F m G P ((A 0).sm m) (A 0).shared)
    (hd : ((A 0).sm m).divCount = 0) (ht : ((A 0).sm m).tx.data = []) (hr : ((A 0).sm m).rx.data = []) (hc : Clean ((A N).sm m))
    {βs : List (Nat → Bool)} {a : Nat → Nat} (hw : ∀ i, (arriving ops N)[i]? = βs[i]?.map fun β => (a i, wordOf β 32 f)) :
    let start := frameAt T (F.cfg m).div a
    readyAt T (F.cfg m).div a βs.length ≤ N →
    (∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t < T → d.Allows β c (extAt sched (start i + t))) →
    (∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → start i + t ≤ N → (i + 1 < βs.length → start i + t < start (i + 1) + d.kept c) →
      d.Shown β c (A (start i + t)).outputs) ∧
    (∀ t, t ≤ N → (∀ i, i < βs.length → ¬ (start i ≤ t ∧ t < start i + T)) → ∀ β, d.Shown β 0 (A t).outputs) ∧
    taken m A ops 0 N ++ ((A N).sm m).rx.data = βs.flatMap fun β => rx.map (wordOf β 32) := by
  intro start hend hin
  have hdiv := h.waits.div
  have hF := h.waits.solo
  have mono := fun {i j} => readyAt_mono (T := T) hdiv a (i := i) (j := j)
  have next : ∀ i, readyAt T (F.cfg m).div a (i + 1) = start i + T := fun _ => rfl
  have later : ∀ i, readyAt T (F.cfg m).div a i ≤ start i := fun i => by
    obtain ⟨r, h1, -⟩ := looks_spec hdiv (readyAt T (F.cfg m).div a i) (a i)
    exact Nat.le_trans (Nat.le_add_right _ r) (Nat.le_of_eq h1.symm)
  have of : ∀ t, t ≤ N → Of F m (A t) := hA.of hF ho h0
  have clean : ∀ t, t ≤ N → Clean ((A t).sm m) := fun t ht => hA.clean hF ho h0 hc (N - t) t (by omega)
  have more : ∀ e j k, k ≤ (sent ops 0 e).length → (sent ops 0 e).drop k ++ sent ops e j = (sent ops 0 (e + j)).drop k := fun e j k hk => by
    rw [sent_add, Nat.zero_add, List.drop_append_of_le_length hk]
  have longer : ∀ e j, (sent ops 0 (e + j)).length = (sent ops 0 e).length + (sent ops e j).length := fun e j => by
    rw [sent_add, Nat.zero_add, List.length_append]
  have all : (sent ops 0 N).length = βs.length := by
    have e : arriving ops N = βs.mapIdx fun i β => (a i, wordOf β 32 f) := List.ext_getElem? fun i => by rw [hw, List.getElem?_mapIdx]
    rw [← arriving_words, List.length_map, e, List.length_mapIdx]
  -- the machine is ready for word `k`, and what is left of frame `k - 1` is at the pins and stays
  -- there
  have stage : ∀ k, k ≤ βs.length → ∀ e, readyAt T (F.cfg m).div a k = e →
      Home F m G P ((A e).sm m) (A e).shared ∧ ((A e).sm m).divCount = 0 ∧ k ≤ (sent ops 0 e).length ∧
      ((A e).sm m).tx.data = (sent ops 0 e).drop k ∧
      taken m A ops 0 e ++ ((A e).sm m).rx.data = (βs.take k).flatMap (fun β => rx.map (wordOf β 32)) ∧
      (∀ i β, i < k → βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → (i + 1 < k → start i + t ≤ start (i + 1)) →
        d.Shown β c (A (min (start i + t) e)).outputs) ∧
      ∀ t, t ≤ e → (∀ i, i < k → ¬ (start i ≤ t ∧ t < start i + T)) → ∀ β, d.Shown β 0 (A t).outputs := by
    intro k
    induction k with
    | zero =>
        rintro _ e rfl
        show Home F m G P ((A 0).sm m) (A 0).shared ∧ _
        exact ⟨hh, hd, Nat.zero_le _, by show ((A 0).sm m).tx.data = _; rw [ht]; rfl,
          by rw [show ((A (readyAt T (F.cfg m).div a 0)).sm m).rx.data = [] from hr]; rfl,
          fun i _ hi => absurd hi (Nat.not_lt_zero i), fun t ht _ => by
            obtain rfl : t = 0 := Nat.le_zero.mp ht
            exact h.rests h0 hh⟩
    | succ k ih =>
        rintro hk _ rfl
        generalize he : readyAt T (F.cfg m).div a k = e
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih (by omega) e he
        obtain ⟨β, hβ⟩ : ∃ β, βs[k]? = some β := ⟨βs[k], List.getElem?_eq_getElem hk⟩
        have hwk : (arriving ops N)[k]? = some (a k, wordOf β 32 f) := by rw [hw k, hβ]; rfl
        obtain ⟨r, r1, r2, r3, r4⟩ := looks_spec hdiv e (a k)
        have hs : start k = e + r := by show looks _ (readyAt T (F.cfg m).div a k) _ = _; rw [he, r1]
        have hn : readyAt T (F.cfg m).div a (k + 1) = e + r + T := congrArg (· + T) hs
        have hN : e + r + T ≤ N := hn ▸ Nat.le_trans (mono hk) hend
        rw [hn]
        -- nothing is there when it looks, until the word has come
        have w := h.waits.wait (hA.from e r (by omega)) (fun j _ => ho _ (by omega)) (of e (by omega)) i1 i2 (clean _ (by omega)) fun j hj hdj => by
          rw [i4, more e j k i3]
          exact List.drop_eq_nil_of_le ((arriving_split hwk (by omega)).1 (r4 j hj hdj))
        obtain ⟨j1, j2, j3, j4, -⟩ := w r (Nat.le_refl _)
        have m2 := (arriving_split hwk (t := e + r) (by omega)).2 r3
        obtain ⟨m1, m3⟩ := List.getElem?_eq_some_iff.mp m2
        rw [i4, more e r k i3, List.drop_eq_getElem_cons m1, m3] at j3
        obtain ⟨n1, n2, n3, n4, n5⟩ := h.frame (hA.from (e + r) T hN) (fun j _ => ho _ (by omega)) (of _ (by omega)) j1 (j2 r2) j3
          (by have := hin k β hβ; rwa [hs] at this) (clean _ hN)
        refine ⟨n2, n3, ?_, ?_, ?_, fun i β' hi hβ' c t ht hlast => ?_, fun t ht hout => ?_⟩
        · rw [longer]; omega
        · rw [n4, more _ _ _ m1]
        · rw [taken_add, Nat.zero_add, List.append_assoc, n5, ← List.append_assoc, taken_add, Nat.zero_add, List.append_assoc (taken m A ops 0 e), j4, i5,
            List.take_add_one, hβ, List.flatMap_append]
          simp
        · by_cases hik : i = k
          · subst hik
            obtain rfl : β' = β := by rw [hβ] at hβ'; exact (Option.some.inj hβ').symm
            rw [hs, show min (e + r + t) (e + r + T) = e + r + min t T by omega]; exact n1 c t ht
          · have hl := hlast (by omega)
            have i8 := i6 i β' (by omega) hβ' c t ht fun _ => hl
            have h1 : start (i + 1) ≤ e + r := by
              by_cases hi1 : i + 1 = k
              · rw [hi1, hs]; exact Nat.le_refl _
              · have h2 := mono (show i + 2 ≤ k by omega)
                rw [he, show i + 2 = i + 1 + 1 from rfl, next] at h2
                omega
            rw [Nat.min_eq_left (by omega)]
            by_cases h2 : start i + t ≤ e
            · rwa [Nat.min_eq_left h2] at i8
            · obtain ⟨j, hj⟩ : ∃ j, start i + t = e + j := ⟨start i + t - e, by omega⟩
              rw [Nat.min_eq_right (by omega)] at i8
              rw [hj, (of _ (by omega)).outputs (of e (by omega)) (w j (by omega)).2.2.2.2]
              exact i8
        · by_cases h1 : t ≤ e
          · exact i7 t h1 fun i hi => hout i (by omega)
          · by_cases h2 : t ≤ e + r
            · obtain ⟨j, rfl⟩ : ∃ j, t = e + j := ⟨t - e, by omega⟩
              exact h.rests (of _ (by omega)) (w j (by omega)).1
            · have := hout k (Nat.lt_succ_self k)
              rw [hs] at this
              obtain rfl : t = e + r + T := by omega
              exact h.rests (of _ hN) n2
  -- after the last frame nothing comes any more
  generalize he : readyAt T (F.cfg m).div a βs.length = e at hend
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := stage βs.length (Nat.le_refl _) e he
  obtain ⟨n, rfl⟩ : ∃ n, N = e + n := ⟨N - e, by omega⟩
  have w := h.waits.wait (hA.from e n (by omega)) (fun j _ => ho _ (by omega)) (of e (by omega)) i1 i2 hc fun j hj _ => by
    rw [i4, more e j _ i3]
    refine List.drop_eq_nil_of_le ?_
    have h1 := longer (e + j) (n - j)
    rw [show e + j + (n - j) = e + n by omega, all] at h1
    omega
  -- a frame until the next one begins
  have whole : ∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → start i + t ≤ e + n → (i + 1 < βs.length → start i + t ≤ start (i + 1)) →
      d.Shown β c (A (start i + t)).outputs := fun i β hβ c t ht hN hl => by
    have i8 := i6 i β (List.getElem?_eq_some_iff.mp hβ).1 hβ c t ht hl
    by_cases h2 : start i + t ≤ e
    · rwa [Nat.min_eq_left h2] at i8
    · obtain ⟨j, hj⟩ : ∃ j, start i + t = e + j := ⟨start i + t - e, by omega⟩
      rw [Nat.min_eq_right (by omega)] at i8
      rw [hj, (of _ (by omega)).outputs (of e (by omega)) (w j (by omega)).2.2.2.2]
      exact i8
  -- the clocks of a frame before its first edge, even if more frames have begun by then
  have first : ∀ l i, i + l + 1 = βs.length → ∀ x, start i ≤ x → x < start i + d.quiet → x ≤ e + n → ∃ β, d.Shown β 0 (A x).outputs := by
    have one : ∀ i, i < βs.length → ∀ x, start i ≤ x → x < start i + d.quiet → x ≤ e + n → (i + 1 < βs.length → x ≤ start (i + 1)) →
        ∃ β, d.Shown β 0 (A x).outputs := fun i hi x h1 h2 h3 h4 => by
      obtain ⟨c, h5, h6⟩ := d.quiet_spec (t := x - start i) (by omega)
      have h7 := whole i βs[i] (List.getElem?_eq_getElem hi) c (x - start i) h5
      rw [show start i + (x - start i) = x by omega] at h7
      exact ⟨βs[i], d.still_shown h6 (h7 h3 h4)⟩
    intro l
    induction l with
    | zero => intro i hi x h1 h2 h3; exact one i (by omega) x h1 h2 h3 fun h => by omega
    | succ l ih =>
        intro i hi x h1 h2 h3
        by_cases h4 : x ≤ start (i + 1)
        · exact one i (by omega) x h1 h2 h3 fun _ => h4
        · have h5 := later (i + 1)
          rw [next] at h5
          exact ih (i + 1) (by omega) x (by omega) (by omega) h3
  refine ⟨fun i β hβ c t ht hN hl => ?_, fun t ht hout => ?_, ?_⟩
  · by_cases h1 : i + 1 < βs.length ∧ start (i + 1) < start i + t
    · have h2 := hl h1.1
      unfold Drawing.kept at h2
      split at h2
      · rename_i hi
        obtain ⟨β', h3⟩ := first (βs.length - (i + 2)) (i + 1) (by omega) (start i + t) (by omega) h2 hN
        exact d.restsAt_shown hi h3
      · omega
    · exact whole i β hβ c t ht hN fun h2 => by omega
  · by_cases h1 : t ≤ e
    · exact i7 t h1 hout
    · obtain ⟨j, rfl⟩ : ∃ j, t = e + j := ⟨t - e, by omega⟩
      exact h.rests (of _ ht) (w j (by omega)).1
  · rw [taken_add, Nat.zero_add, List.append_assoc, (w n (Nat.le_refl _)).2.2.2.1, i5, List.take_length]

end Wave
