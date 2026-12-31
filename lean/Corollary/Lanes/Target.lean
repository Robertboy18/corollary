import Corollary.Lanes.Slave
import Corollary.Programs.Swd

/-!
# An SWD target per lane

The model of an SWD target from `Corollary.Programs.Swd`, for all lanes at once. The bits on SWDIO
are packed. SWCLK, the phase, the counters and the direction are there only once, because they are
the same in every lane. The shift register is kept as the list of the bits that have come in, one
packed number of flags for each. `Target.query` puts everything that the next step needs to know
about the data into one word, and `Target.next_at` says that with the right answer the step is
`SwdTarget.step` in every lane.
-/

namespace Corollary.Lanes

/-- The number with the bits `l`, bit 0 first. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: l => b.toNat + 2 * ofBits l

/-- One more bit at the end is the next higher bit of the number. -/
theorem ofBits_concat (b : Bool) : ∀ l : List Bool, ofBits (l ++ [b]) = ofBits l + (if b then 2 ^ l.length else 0)
  | [] => by cases b <;> rfl
  | c :: l => by
      rw [List.cons_append, ofBits, ofBits_concat b l, ofBits, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Bit `i` of the number is element `i` of the list. -/
theorem ofBits_testBit : ∀ (l : List Bool) (i : Nat), (ofBits l).testBit i = l.getD i false
  | [], i => by simp [ofBits]
  | b :: l, 0 => by cases b <;> simp [ofBits, Nat.testBit_zero] <;> omega
  | b :: l, i + 1 => by
      have h : ofBits (b :: l) / 2 = ofBits l := by cases b <;> simp [ofBits] <;> omega
      rw [Nat.testBit_succ, h, ofBits_testBit l i]
      simp

/-- The number whose bits are the flags of lane `a`. -/
def bitsAt (l : List Nat) (a : Nat) : Nat := ofBits (l.map (flag · a))

/-- `SwdTarget` in every lane. -/
structure Target where
  swclk : Fin 20
  swdio : Fin 8
  readData : List Nat
  clkPrev : Bool
  phase : Nat
  /-- `SwdTarget.bitCnt` in the phases that do not collect bits. -/
  cnt : Nat
  /-- The bits received in this phase. -/
  bits : List Nat
  rnw : Bool
  readIdx : Nat
  drive : Bool
  level : Nat
  requests : List (List Nat)
  written : List (List Nat × Nat)
  deriving DecidableEq

/-- The target in lane `a`. -/
def Target.at (m : Target) (a : Nat) : SwdTarget :=
  { swclk := m.swclk, swdio := m.swdio, readData := m.readData.map (get 32 · a), clkPrev := m.clkPrev
    phase := m.phase, bitCnt := if m.phase = 0 ∨ m.phase = 5 then m.bits.length else m.cnt
    shift := bitsAt m.bits a, rnw := m.rnw, readIdx := m.readIdx, drive := m.drive, level := flag m.level a
    requests := m.requests.map fun l => (bitsAt l a, SwdTarget.requestOk (bitsAt l a))
    written := m.written.map fun x => (bitsAt x.1 a, Programs.oddOnes (bitsAt x.1 a) 32 == flag x.2 a) }

/-- The target before a run, in every lane, with the words `rd` to hand out. -/
def Target.start (swclk : Fin 20) (swdio : Fin 8) (rd : List Nat) : Target :=
  { swclk := swclk, swdio := swdio, readData := rd, clkPrev := false, phase := 0, cnt := 0, bits := [], rnw := false
    readIdx := 0, drive := false, level := 0, requests := [], written := [] }

/-- In a lane, `Target.start` is a fresh target with that lane's words. -/
theorem Target.start_at (swclk : Fin 20) (swdio : Fin 8) (rd : List Nat) (a : Nat) :
    (Target.start swclk swdio rd).at a = { swclk := swclk, swdio := swdio, readData := rd.map (get 32 · a) } := by
  simp [Target.start, Target.at, bitsAt, ofBits]

/-- `k l`, with every number in the lists of `l` computed first. -/
def forceLists {β : Type _} : List (List Nat) → (List (List Nat) → β) → β
  | [], k => k []
  | x :: l, k => forceList x fun x => forceLists l fun l => k (x :: l)

/-- `forceLists` doesn't change the value. -/
@[simp] theorem forceLists_eq {β : Type _} : ∀ (l : List (List Nat)) (k : List (List Nat) → β), forceLists l k = k l
  | [], _ => rfl
  | x :: l, k => by simp [forceLists, forceLists_eq l]

/-- `k l`, with every number in `l` computed first. -/
def forcePairs {β : Type _} : List (List Nat × Nat) → (List (List Nat × Nat) → β) → β
  | [], k => k []
  | (x, y) :: l, k => forceList x fun x => force y fun y => forcePairs l fun l => k ((x, y) :: l)

/-- `forcePairs` doesn't change the value. -/
@[simp] theorem forcePairs_eq {β : Type _} : ∀ (l : List (List Nat × Nat)) (k : List (List Nat × Nat) → β),
    forcePairs l k = k l
  | [], _ => rfl
  | (x, y) :: l, k => by simp [forcePairs, forcePairs_eq l]

/-- `k m`, with every field of `m` that changes computed first. -/
def Target.norm {β : Type _} (m : Target) (k : Target → β) : β :=
  match m with
  | ⟨ck, io, rd, cp, ph, cn, bs, rw, ri, dr, lv, rq, wr⟩ =>
      forceBool cp fun cp => force ph fun ph => force cn fun cn => forceList bs fun bs => forceBool rw fun rw =>
      force ri fun ri => forceBool dr fun dr => force lv fun lv => forceLists rq fun rq => forcePairs wr fun wr =>
      k ⟨ck, io, rd, cp, ph, cn, bs, rw, ri, dr, lv, rq, wr⟩

/-- `Target.norm` doesn't change the value. -/
@[simp] theorem Target.norm_eq {β : Type _} (m : Target) (k : Target → β) : m.norm k = k m := by
  cases m; simp [Target.norm]

/-- `SwdTarget.readWord` in every lane. -/
def Target.readWord (m : Target) : Nat := nth m.readData m.readIdx 0

/-- Bit `i` of the word to send, as a flag. -/
def Target.readBit (u : Nat) (m : Target) (i : Nat) : Nat := (m.readWord >>> i) &&& u

/-- The parity of the word to send, as a flag. -/
def Target.readParity (u : Nat) (m : Target) : Nat :=
  (List.range 32).foldl (fun P i => P ^^^ (m.readWord >>> i)) 0 &&& u

/-- What the next step needs to know about the data, when SWDIO and SWCLK have the flags `L` and
`C`: bit 0 is SWCLK, bit 1 SWDIO before a request, bit 2 the direction bit of a request. -/
def Target.query (m : Target) (L C : Nat) : Nat :=
  C ||| (if !m.clkPrev && decide (m.phase = 0) && m.bits.isEmpty then (L &&& C) <<< 1 else 0) |||
    (if !m.clkPrev && decide (m.phase = 0) && decide (m.bits.length = 7) then (nth m.bits 2 0 &&& C) <<< 2 else 0)

/-- `SwdTarget.step` in every lane. `L` are the flags of SWDIO, and `w` is the answer to
`Target.query`. -/
def Target.next (u : Nat) (m : Target) (L : Nat) (w : Word) : Target :=
  if !(w.getLsbD 0 && !m.clkPrev) then { m with clkPrev := w.getLsbD 0 }
  else match m.phase with
    | 0 =>
        if m.bits.isEmpty && !w.getLsbD 1 then { m with clkPrev := true }
        else if m.bits.length = 7 then
          { m with phase := 1, cnt := 0, bits := [], rnw := w.getLsbD 2, requests := m.requests ++ [m.bits ++ [L]]
                   clkPrev := true }
        else { m with bits := m.bits ++ [L], clkPrev := true }
    | 1 => { m with phase := 2, cnt := 0, drive := true, level := u, clkPrev := true }
    | 2 =>
        if m.cnt < 2 then { m with cnt := m.cnt + 1, level := 0, clkPrev := true }
        else if m.rnw then { m with phase := 3, cnt := 0, level := m.readBit u 0, clkPrev := true }
        else { m with phase := 4, drive := false, clkPrev := true }
    | 3 =>
        if m.cnt < 31 then { m with cnt := m.cnt + 1, level := m.readBit u (m.cnt + 1), clkPrev := true }
        else if m.cnt = 31 then { m with cnt := 32, level := m.readParity u, clkPrev := true }
        else { m with phase := 6, drive := false, readIdx := m.readIdx + 1, clkPrev := true }
    | 4 => { m with phase := 5, bits := [], clkPrev := true }
    | 5 =>
        if m.bits.length < 32 then { m with bits := m.bits ++ [L], clkPrev := true }
        else { m with phase := 0, bits := [], written := m.written ++ [(m.bits, L)], clkPrev := true }
    | _ => { m with phase := 0, bits := [], clkPrev := true }

/-- The target stays on its two pins. -/
theorem Target.next_pins (u : Nat) (m : Target) (L : Nat) (w : Word) :
    (m.next u L w).swdio = m.swdio ∧ (m.next u L w).swclk = m.swclk := by
  simp only [Target.next]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- Whether two targets differ only in their data, if at all. -/
def Target.same (m m' : Target) : Bool :=
  m.phase == m'.phase && m.swclk == m'.swclk && m.swdio == m'.swdio && m.readData.length == m'.readData.length &&
    m.clkPrev == m'.clkPrev && m.cnt == m'.cnt && m.bits.length == m'.bits.length && m.rnw == m'.rnw &&
    m.readIdx == m'.readIdx && m.drive == m'.drive &&
    m.requests.map List.length == m'.requests.map List.length &&
    m.written.map (·.1.length) == m'.written.map (·.1.length)

/-- The target with the data of `m` in the lanes of `A` and of `m'` in the lanes of `B`. -/
def Target.join (A B : Nat) (m m' : Target) : Target :=
  { m with readData := List.zipWith (pick A B) m.readData m'.readData, bits := List.zipWith (pick A B) m.bits m'.bits
           level := pick A B m.level m'.level, requests := List.zipWith (List.zipWith (pick A B)) m.requests m'.requests
           written := List.zipWith (fun x y => (List.zipWith (pick A B) x.1 y.1, pick A B x.2 y.2)) m.written m'.written }

section Correct

variable {n a : Nat}

/-- In a lane, the joined bits are those of one of the two. -/
theorem bitsAt_pick (ha : a < n) (T : Nat) {l m : List Nat} (h : l.length = m.length) :
    bitsAt (List.zipWith (pick (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n))) l m) a =
      if flag T a then bitsAt l a else bitsAt m a := by
  have e : ∀ l : List Nat, l.map (flag · a) = l.map fun X => (get 1 X a).getLsbD 0 := by
    intro l; simp only [flag_eq_get (w := 1) (by decide)]
  rw [bitsAt, bitsAt, bitsAt, e, e, e, map_pick (by decide) ha T (fun v => v.getLsbD 0) l m h]
  cases flag T a <;> rfl

/-- In a lane, the joined target is one of the two. -/
theorem Target.join_at (ha : a < n) (T : Nat) {m m' : Target} (h : m.same m' = true) :
    (m.join (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)) m').at a = if flag T a then m.at a else m'.at a := by
  obtain ⟨_, _, rd, _, _, _, bs, _, _, _, _, rq, wr⟩ := m
  obtain ⟨_, _, rd', _, _, _, bs', _, _, _, _, rq', wr'⟩ := m'
  simp only [Target.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hrd⟩, h5⟩, h6⟩, hbs⟩, h8⟩, h9⟩, h10⟩, hrq⟩, hwr⟩ := h
  subst h1 h2 h3 h5 h6 h8 h9 h10
  have hq : ∀ (l l' : List (List Nat)), l.map List.length = l'.map List.length →
      (List.zipWith (List.zipWith (pick (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)))) l l').map (bitsAt · a) =
        if flag T a then l.map (bitsAt · a) else l'.map (bitsAt · a) := by
    intro l
    induction l with
    | nil => intro l' h; cases l' <;> simp_all
    | cons x l ih =>
        intro l' h
        match l', h with
        | y :: l', h =>
            simp only [List.map_cons, List.cons.injEq] at h
            rw [List.zipWith_cons_cons, List.map_cons, ih l' h.2, bitsAt_pick ha T h.1]
            cases flag T a <;> simp
  have hw : ∀ (l l' : List (List Nat × Nat)), l.map (·.1.length) = l'.map (·.1.length) →
      (List.zipWith (fun x y => (List.zipWith (pick (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n))) x.1 y.1,
          pick (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)) x.2 y.2)) l l').map
            (fun x => (bitsAt x.1 a, Programs.oddOnes (bitsAt x.1 a) 32 == flag x.2 a)) =
        if flag T a then l.map (fun x => (bitsAt x.1 a, Programs.oddOnes (bitsAt x.1 a) 32 == flag x.2 a))
        else l'.map (fun x => (bitsAt x.1 a, Programs.oddOnes (bitsAt x.1 a) 32 == flag x.2 a)) := by
    intro l
    induction l with
    | nil => intro l' h; cases l' <;> simp_all
    | cons x l ih =>
        intro l' h
        match l', h with
        | y :: l', h =>
            simp only [List.map_cons, List.cons.injEq] at h
            rw [List.zipWith_cons_cons, List.map_cons, ih l' h.2, bitsAt_pick ha T h.1, flag_pick ha T]
            cases flag T a <;> simp
  have hr : ∀ l : List (List Nat), l.map (fun l => (bitsAt l a, SwdTarget.requestOk (bitsAt l a))) =
      (l.map (bitsAt · a)).map fun v => (v, SwdTarget.requestOk v) := by
    intro l; rw [List.map_map]; rfl
  simp only [Target.join, Target.at, bitsAt_pick ha T hbs, flag_pick ha T, map_get_pick (by decide : 32 ≤ 64) ha T _ _ hrd,
    hr, hq _ _ hrq, hw _ _ hwr, List.length_zipWith, hbs, Nat.min_self]
  cases flag T a <;> rfl

/-- In a lane, the word to send is the one of that lane's target. -/
theorem Target.readWord_at (m : Target) (a : Nat) : get 32 m.readWord a = (m.at a).readWord := by
  have h0 : get 32 0 a = 0 := by simp [get]
  rw [Target.readWord, SwdTarget.readWord, ← nth_eq, ← h0]
  exact (nth_map (get 32 · a) 0 m.readData m.readIdx).symm

/-- In a lane, the bit to send is the one of that lane's target. -/
theorem Target.readBit_at (ha : a < n) (m : Target) {i : Nat} (hi : i < 32) :
    flag (m.readBit (ones n) i) a = (m.at a).readWord.getLsbD i := by
  rw [Target.readBit, flag_and, flag_ones ha, Bool.and_true, flag_shiftRight hi, readWord_at]

/-- In a lane, the parity bit is the one of that lane's word. -/
theorem Target.readParity_at (ha : a < n) (m : Target) :
    flag (m.readParity (ones n)) a = Programs.oddOnes (m.at a).readWord.toNat 32 := by
  have key : ∀ (l : List Nat) (P c : Nat), (∀ i ∈ l, i < 32) → flag P a = decide (c % 2 = 1) →
      flag (l.foldl (fun P i => P ^^^ (m.readWord >>> i)) P) a =
        decide ((l.foldl (fun c i => c + (m.at a).readWord.toNat / 2 ^ i % 2) c) % 2 = 1) := by
    intro l
    induction l with
    | nil => intro P c _ h; exact h
    | cons i l ih =>
        intro P c hl h
        refine ih _ _ (fun j hj => hl j (by simp [hj])) ?_
        have hb : flag (m.readWord >>> i) a = decide ((m.at a).readWord.toNat / 2 ^ i % 2 = 1) := by
          rw [flag_shiftRight (hl i (by simp)), readWord_at, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        rw [flag_xor, h, hb]
        have h1 := Nat.mod_two_eq_zero_or_one c
        have h2 := Nat.mod_two_eq_zero_or_one ((m.at a).readWord.toNat / 2 ^ i)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [Nat.add_mod, h1, h2]
  rw [Target.readParity, flag_and, flag_ones ha, Bool.and_true,
    key (List.range 32) 0 0 (fun i hi => List.mem_range.mp hi) (by simp), Programs.oddOnes]

/-- One more bit at the end is the next higher bit of each lane's number. -/
theorem bitsAt_concat (l : List Nat) (L a : Nat) :
    bitsAt (l ++ [L]) a = bitsAt l a + (if flag L a then 2 ^ l.length else 0) := by
  simp [bitsAt, ofBits_concat]

/-- **One step of the target.** In every lane that gives the answer, the packed target does what
`SwdTarget.step` does. -/
theorem Target.next_at (ha : a < n) (m : Target) {L C : Nat} (hC : C &&& ones n = C) {w : Word}
    (h : get 32 (m.query L C) a = w) :
    (m.next (ones n) L w).at a = (m.at a).step (flag C a) (flag L a) ∧ w.getLsbD 0 = flag C a := by
  have mask : ∀ X Y : Nat, Y &&& ones n = Y → (X &&& Y) &&& ones n = X &&& Y := by
    intro X Y hY; rw [Nat.and_assoc, hY]
  have bits : ∀ i, i < 32 → w.getLsbD i = (((decide (i = 0) && flag C a) ||
      ((!m.clkPrev && decide (m.phase = 0) && m.bits.isEmpty) && (decide (i = 1) && (flag L a && flag C a)))) ||
      ((!m.clkPrev && decide (m.phase = 0) && decide (m.bits.length = 7)) &&
        (decide (i = 2) && (flag (nth m.bits 2 0) a && flag C a)))) := by
    intro i hi
    have hc0 : C.testBit (64 * a + i) = (decide (i = 0) && flag C a) := by
      have := testBit_flag_shl (a := a) (i := i) (j := 0) hC (by omega) (by decide)
      simpa using this
    have h1 := testBit_flag_shl (a := a) (i := i) (j := 1) (mask L C hC) (by omega) (by decide)
    have h2 := testBit_flag_shl (a := a) (i := i) (j := 2) (mask (nth m.bits 2 0) C hC) (by omega) (by decide)
    simp only [flag_and] at h1 h2
    rw [← h, getLsbD_get, Target.query]
    simp only [Nat.testBit_or, testBit_ite, hc0, h1, h2, hi, decide_true, Bool.true_and]
  have b0 : w.getLsbD 0 = flag C a := by rw [bits 0 (by decide)]; simp
  have b1 : w.getLsbD 1 = ((!m.clkPrev && decide (m.phase = 0) && m.bits.isEmpty) && (flag L a && flag C a)) := by
    rw [bits 1 (by decide)]; simp
  have b2 : w.getLsbD 2 = ((!m.clkPrev && decide (m.phase = 0) && decide (m.bits.length = 7)) &&
      (flag (nth m.bits 2 0) a && flag C a)) := by
    rw [bits 2 (by decide)]; simp
  clear bits h
  refine ⟨?_, b0⟩
  have hr : ∀ i, i < 32 → flag (m.readBit (ones n) i) a = (m.at a).readWord.getLsbD i := fun i hi => m.readBit_at ha hi
  have hp := m.readParity_at ha
  have hn : ∀ l : List Nat, l.length = 7 → (bitsAt (l ++ [L]) a / 4 % 2 = 1) = (flag (nth l 2 0) a = true) := by
    intro l hl
    have := ofBits_testBit ((l ++ [L]).map (flag · a)) 2
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    match l, hl with
    | [_, _, x, _, _, _, _], _ =>
      exact (decide_eq_true_eq (p := _ = 1)).symm.trans (congrArg (· = true) this)
  obtain ⟨ck, io, rd, cp, ph, cn, bs, rw', ri, dr, lv, rq, wr⟩ := m
  simp only [Target.next, b0, b1, b2]
  cases hc : flag C a
  · simp [SwdTarget.step, Target.at]
  · cases cp
    · match ph with
      | 0 =>
          by_cases he : bs = []
          · subst he
            cases hl : flag L a <;> simp [SwdTarget.step, Target.at, hl, bitsAt, ofBits]
          · have hb : bs.length ≠ 0 := by simpa using he
            by_cases h7 : bs.length = 7
            · have hn := hn bs h7
              rw [bitsAt_concat, h7] at hn
              simp [SwdTarget.step, Target.at, he, h7, bitsAt_concat, hn]
              simp [bitsAt, ofBits]
            · simp [SwdTarget.step, Target.at, he, h7, bitsAt_concat]
      | 1 => simp [SwdTarget.step, Target.at, flag_ones ha]
      | 2 =>
          by_cases h2 : cn < 2
          · simp [SwdTarget.step, Target.at, h2]
          · cases rw'
            · simp [SwdTarget.step, Target.at, h2]
            · have := hr 0 (by decide)
              simp [SwdTarget.step, Target.at, h2] at this ⊢
              exact this
      | 3 =>
          by_cases h2 : cn < 31
          · have := hr (cn + 1) (by omega)
            simp [SwdTarget.step, Target.at, h2] at this ⊢
            exact this
          · by_cases h3 : cn = 31
            · subst h3
              simp [SwdTarget.step, Target.at] at hp ⊢
              exact hp
            · simp [SwdTarget.step, Target.at, h2, h3]
      | 4 => simp [SwdTarget.step, Target.at, bitsAt, ofBits]
      | 5 =>
          by_cases h2 : bs.length < 32
          · simp [SwdTarget.step, Target.at, h2, bitsAt_concat]
          · simp [SwdTarget.step, Target.at, h2]
            simp [bitsAt, ofBits]
      | ph + 6 => simp [SwdTarget.step, Target.at, bitsAt, ofBits]
    · simp [SwdTarget.step, Target.at]

end Correct

end Corollary.Lanes
