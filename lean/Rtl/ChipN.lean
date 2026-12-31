import Rtl.ChipM
set_option linter.all false

/-!
# Reading over SPI

A host reads a register with a frame of 40 bits like the one of a write, and the value comes back on
MISO while the host sends 32 zeros. `read_frame` says that such a frame is one register read, in its
67th clock, and what the host sees at the forty rising edges of SCK: eight zeros and then the value
that the register file shows in the clock of the read, the most significant bit first. What that
value is comes in `Rtl.ChipO`.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs

/-! ## One clock of the output side of the port -/

/-- What decides MISO while the port is selected: SCK in the synchronizer (`s`) and the clock before
(`d`), the number of bits so far (`c`), the word that is going out (`o`), MISO itself (`m`) and the
read strobe (`q`). -/
structure Port (r : Spi.Regs) (s : BitVec 2) (d : BitVec 1) (c : BitVec 6) (o : Word) (m q : BitVec 1) : Prop where
  sck : r.sck_s = s
  sckd : r.sck_d = d
  cs : r.cs_s = 0#2
  cnt : r.bit_cnt = c
  out : r.shift_out = o
  miso : r.miso = m
  rd : r.rd_strobe = q

variable {r : Spi.Regs} {i : Spi.In} {c : BitVec 6} {o : Word} {m x b : BitVec 1}

/-- If the levels of the SPI pins are `(x, b, 0)`, SCK is `x` and CS_n is low. -/
theorem pinsOf_eq (h : pinsOf i = (x, b, 0)) : i.sck = x ∧ i.cs_n = 0#1 := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact ⟨h1, (Prod.mk.inj h2).2⟩

/-- SCK has no edge: nothing but the synchronizer moves. -/
theorem Port.quiet {s : BitVec 2} {d : BitVec 1} (h : Port r s d c o m 0#1) (hp : pinsOf i = (x, b, 0)) (hq : s.extractLsb' 1 1 = d) :
    Port (Spi.next i r) (s.extractLsb' 0 1 ++ x) d c o m 0#1 := by
  obtain ⟨p1, p2⟩ := pinsOf_eq hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst h1 h2 h4 h5 h6 p1
  constructor <;> simp only [rtl_net] <;> bv_decide

/-- SCK rises: one more bit. -/
theorem Port.rise (h : Port r 3#2 0#1 c o m 0#1) (hp : pinsOf i = (1, b, 0)) (hc : c ≠ 7#6) : Port (Spi.next i r) 3#2 1#1 (c + 1#6) o m 0#1 := by
  obtain ⟨p1, p2⟩ := pinsOf_eq hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst h4 h5 h6
  constructor <;> simp only [rtl_net] <;> bv_decide

/-- SCK falls during the data bits: the next bit goes to MISO. -/
theorem Port.fall (h : Port r 0#2 1#1 c o m 0#1) (hp : pinsOf i = (0, b, 0)) (h8 : 8#6 ≤ c) (h40 : c < 40#6) :
    Port (Spi.next i r) 0#2 0#1 c (o.extractLsb' 0 31 ++ 0#1) (o.extractLsb' 31 1) 0#1 := by
  obtain ⟨p1, p2⟩ := pinsOf_eq hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst h4 h5 h6
  constructor <;> simp only [rtl_net] <;> bv_decide

/-- SCK falls during the command bits: MISO is low. -/
theorem Port.low (h : Port r 0#2 1#1 c o m 0#1) (hp : pinsOf i = (0, b, 0)) (h8 : c < 8#6) : Port (Spi.next i r) 0#2 0#1 c o 0#1 0#1 := by
  obtain ⟨p1, p2⟩ := pinsOf_eq hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst h4 h5 h6
  constructor <;> simp only [rtl_net] <;> bv_decide

/-- SCK rises for the eighth time: the command is complete, and there may be a read strobe. -/
theorem Port.rise7 (h : Port r 3#2 0#1 7#6 o m 0#1) (hp : pinsOf i = (1, b, 0)) : ∃ q, Port (Spi.next i r) 3#2 1#1 8#6 o m q := by
  obtain ⟨p1, p2⟩ := pinsOf_eq hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst h5 h6
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp only [rtl_net] <;> bv_decide

/-- The clock of the read: the SPI port takes the value that the register file shows. -/
theorem Port.read (h : Port r 3#2 1#1 c o m 1#1) (hp : pinsOf i = (1, b, 0)) : Port (Spi.next i r) 3#2 1#1 c i.rdata m 0#1 := by
  obtain ⟨p1, p2⟩ := pinsOf_eq hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst h4 h5 h6
  constructor <;> simp only [rtl_net] <;> bv_decide

/-! ## One bit, eight clocks -/

/-- MISO on every clock. -/
def misoRun : List Spi.In → Spi.Regs → List Bool
  | [], _ => []
  | i :: is, r => (r.miso == 1#1) :: misoRun is (Spi.next i r)

/-- MISO at the rising edges of SCK. `p` is the level of SCK before the first clock. -/
def sampled (is : List Spi.In) (r : Spi.Regs) (p : Bool) : List Bool :=
  sampleAtRises.go (is.map fun i => i.sck == 1#1) (misoRun is r) p

/-- A bit on the pins lasts eight clocks: SCK is low in four of them and then high in four. -/
theorem eight {is : List Spi.In} (hp : is.map pinsOf = bitP b) : ∃ i0 i1 i2 i3 i4 i5 i6 i7, is = [i0, i1, i2, i3, i4, i5, i6, i7] ∧
    pinsOf i0 = (0, b, 0) ∧ pinsOf i1 = (0, b, 0) ∧ pinsOf i2 = (0, b, 0) ∧ pinsOf i3 = (0, b, 0) ∧
    pinsOf i4 = (1, b, 0) ∧ pinsOf i5 = (1, b, 0) ∧ pinsOf i6 = (1, b, 0) ∧ pinsOf i7 = (1, b, 0) := by
  unfold bitP at hp
  obtain ⟨i0, is, rfl, p0, hp⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨i1, is, rfl, p1, hp⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨i2, is, rfl, p2, hp⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨i3, is, rfl, p3, hp⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨i4, is, rfl, p4, hp⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨i5, is, rfl, p5, hp⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨i6, is, rfl, p6, hp⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨i7, is, rfl, p7, hp⟩ := List.map_eq_cons_iff.mp hp
  obtain rfl := List.map_eq_nil_iff.mp hp
  exact ⟨i0, i1, i2, i3, i4, i5, i6, i7, rfl, p0, p1, p2, p3, p4, p5, p6, p7⟩

/-- What is sampled in one bit is MISO in its fifth clock. -/
theorem sampled_bit {i0 i1 i2 i3 i4 i5 i6 i7 : Spi.In} (rest : List Spi.In) (r : Spi.Regs) (p : Bool)
    (p0 : pinsOf i0 = (0, b, 0)) (p1 : pinsOf i1 = (0, b, 0)) (p2 : pinsOf i2 = (0, b, 0)) (p3 : pinsOf i3 = (0, b, 0))
    (p4 : pinsOf i4 = (1, b, 0)) (p5 : pinsOf i5 = (1, b, 0)) (p6 : pinsOf i6 = (1, b, 0)) (p7 : pinsOf i7 = (1, b, 0)) :
    sampled ([i0, i1, i2, i3, i4, i5, i6, i7] ++ rest) r p =
      ((spiRun [i0, i1, i2, i3] r).2.miso == 1#1) :: sampled rest (spiRun [i0, i1, i2, i3, i4, i5, i6, i7] r).2 true := by
  unfold sampled
  simp only [List.cons_append, List.nil_append, List.map_cons, misoRun, sampleAtRises.go, (pinsOf_eq p0).1, (pinsOf_eq p1).1, (pinsOf_eq p2).1,
    (pinsOf_eq p3).1, (pinsOf_eq p4).1, (pinsOf_eq p5).1, (pinsOf_eq p6).1, (pinsOf_eq p7).1]
  rfl

/-- A data bit: MISO shows the top bit of the word when SCK rises, and the word moves up by one. -/
theorem data_bit {is : List Spi.In} (h : Port r 3#2 1#1 c o m 0#1) (h8 : 8#6 ≤ c) (h40 : c < 40#6) (hp : is.map pinsOf = bitP b)
    (rest : List Spi.In) : Port (spiRun is r).2 3#2 1#1 (c + 1#6) (o.extractLsb' 0 31 ++ 0#1) (o.extractLsb' 31 1) 0#1 ∧
      sampled (is ++ rest) r true = o.getLsbD 31 :: sampled rest (spiRun is r).2 true := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, rfl, p0, p1, p2, p3, p4, p5, p6, p7⟩ := eight hp
  have h7 : c ≠ 7#6 := by bv_decide
  have h4 := (((h.quiet p0 (by decide)).quiet p1 (by decide)).fall p2 h8 h40).quiet p3 (by decide)
  have h8 := (((h4.quiet p4 (by decide)).quiet p5 (by decide)).rise p6 h7).quiet p7 (by decide)
  refine ⟨h8, ?_⟩
  rw [sampled_bit rest r true p0 p1 p2 p3 p4 p5 p6 p7, show (spiRun [i0, i1, i2, i3] r).2.miso = _ from h4.miso]
  congr 1
  bv_decide

/-- One more bit of a read command on the pins: the port counts it, and the host samples a 0 on
MISO. -/
theorem command_bit {is : List Spi.In} (h : Port r 3#2 1#1 c o m 0#1) (h7 : c < 7#6) (hp : is.map pinsOf = bitP b)
    (rest : List Spi.In) : Port (spiRun is r).2 3#2 1#1 (c + 1#6) o 0#1 0#1 ∧
      sampled (is ++ rest) r true = false :: sampled rest (spiRun is r).2 true := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, rfl, p0, p1, p2, p3, p4, p5, p6, p7⟩ := eight hp
  have h4 := (((h.quiet p0 (by decide)).quiet p1 (by decide)).low p2 (by bv_decide)).quiet p3 (by decide)
  have h8 := (((h4.quiet p4 (by decide)).quiet p5 (by decide)).rise p6 (by bv_decide)).quiet p7 (by decide)
  refine ⟨h8, ?_⟩
  rw [sampled_bit rest r true p0 p1 p2 p3 p4 p5 p6 p7, show (spiRun [i0, i1, i2, i3] r).2.miso = _ from h4.miso]
  rfl

/-- The first bit after CS_n has fallen: MISO is low. -/
theorem first_bit {is : List Spi.In} (h : Port r 0#2 0#1 0#6 o 0#1 0#1) (hp : is.map pinsOf = bitP b)
    (rest : List Spi.In) (p : Bool) : Port (spiRun is r).2 3#2 1#1 1#6 o 0#1 0#1 ∧
      sampled (is ++ rest) r p = false :: sampled rest (spiRun is r).2 true := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, rfl, p0, p1, p2, p3, p4, p5, p6, p7⟩ := eight hp
  have h4 := (((h.quiet p0 (by decide)).quiet p1 (by decide)).quiet p2 (by decide)).quiet p3 (by decide)
  have h8 := (((h4.quiet p4 (by decide)).quiet p5 (by decide)).rise p6 (by decide)).quiet p7 (by decide)
  refine ⟨h8, ?_⟩
  rw [sampled_bit rest r p p0 p1 p2 p3 p4 p5 p6 p7, show (spiRun [i0, i1, i2, i3] r).2.miso = _ from h4.miso]
  rfl

/-- The last command bit of a read: the port takes the value that the register file shows in the
last clock of that bit. -/
theorem read_bit {is : List Spi.In} {a : BitVec 7} (h : Port r 3#2 1#1 7#6 o m 0#1) (hp : is.map pinsOf = bitP b)
    (ho : (spiRun is r).1 = List.replicate 7 none ++ [some (.read a)]) (rest : List Spi.In) :
    ∃ i7, is[7]? = some i7 ∧ Port (spiRun is r).2 3#2 1#1 8#6 i7.rdata 0#1 0#1 ∧
      sampled (is ++ rest) r true = false :: sampled rest (spiRun is r).2 true := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, rfl, p0, p1, p2, p3, p4, p5, p6, p7⟩ := eight hp
  have h4 := (((h.quiet p0 (by decide)).quiet p1 (by decide)).low p2 (by decide)).quiet p3 (by decide)
  obtain ⟨q, h7⟩ := ((h4.quiet p4 (by decide)).quiet p5 (by decide)).rise7 p6
  have e : opOf (spiRun [i0, i1, i2, i3, i4, i5, i6] r).2 = some (.read a) := by
    have := congrArg (·[7]?) ho
    exact Option.some.inj this
  have q1 : q = 1#1 := by
    rw [← h7.rd]
    unfold opOf at e
    split at e
    · cases e
    · split at e
      · assumption
      · cases e
  subst q1
  refine ⟨i7, rfl, h7.read p7, ?_⟩
  rw [sampled_bit rest r true p0 p1 p2 p3 p4 p5 p6 p7, show (spiRun [i0, i1, i2, i3] r).2.miso = _ from h4.miso]
  rfl

/-! ## The frame -/

/-- The command bits after the first one, up to the seventh: MISO is low. -/
theorem command_bits : ∀ (bs : List (BitVec 1)) (r : Spi.Regs) (is : List Spi.In) (c : BitVec 6) (o : Word) (m : BitVec 1),
    Port r 3#2 1#1 c o m 0#1 → c.toNat + bs.length = 7 → is.map pinsOf = bs.flatMap bitP → ∀ rest,
    (∃ m, Port (spiRun is r).2 3#2 1#1 7#6 o m 0#1) ∧
      sampled (is ++ rest) r true = List.replicate bs.length false ++ sampled rest (spiRun is r).2 true
  | [], r, is, c, o, m, h, hc, hp, rest => by
      obtain rfl := List.map_eq_nil_iff.mp hp
      have : c = 7#6 := BitVec.eq_of_toNat_eq (by simpa using hc)
      subst this
      exact ⟨⟨m, h⟩, rfl⟩
  | b :: bs, r, is, c, o, m, h, hc, hp, rest => by
      obtain ⟨p, q, rfl, hp, hq⟩ := List.map_eq_append_iff.mp (show is.map pinsOf = bitP b ++ bs.flatMap bitP from hp)
      rw [List.length_cons] at hc
      obtain ⟨h1, h2⟩ := command_bit h (by rw [BitVec.lt_def]; show c.toNat < 7; omega) hp (q ++ rest)
      obtain ⟨h3, h4⟩ := command_bits bs _ q _ _ _ h1 (by rw [BitVec.toNat_add]; show (c.toNat + 1) % 64 + bs.length = 7; omega) hq rest
      rw [spiRun_append, List.append_assoc, h2, h4]
      exact ⟨h3, rfl⟩

/-- The data bits, up to the fortieth: MISO shows the word from its top bit down. -/
theorem data_bits_out : ∀ (bs : List (BitVec 1)) (r : Spi.Regs) (is : List Spi.In) (c : BitVec 6) (o : Word) (m : BitVec 1),
    Port r 3#2 1#1 c o m 0#1 → 8 ≤ c.toNat → c.toNat + bs.length = 40 → is.map pinsOf = bs.flatMap bitP → ∀ rest,
    (∃ o m, Port (spiRun is r).2 3#2 1#1 40#6 o m 0#1) ∧
      sampled (is ++ rest) r true = ((List.range bs.length).map fun j => o.getLsbD (31 - j)) ++ sampled rest (spiRun is r).2 true
  | [], r, is, c, o, m, h, _, hc, hp, rest => by
      obtain rfl := List.map_eq_nil_iff.mp hp
      have : c = 40#6 := BitVec.eq_of_toNat_eq (by simpa using hc)
      subst this
      exact ⟨⟨o, m, h⟩, rfl⟩
  | b :: bs, r, is, c, o, m, h, h8, hc, hp, rest => by
      obtain ⟨p, q, rfl, hp, hq⟩ := List.map_eq_append_iff.mp (show is.map pinsOf = bitP b ++ bs.flatMap bitP from hp)
      rw [List.length_cons] at hc
      have hs : (c + 1#6).toNat = c.toNat + 1 := by rw [BitVec.toNat_add]; show (c.toNat + 1) % 64 = _; omega
      obtain ⟨h1, h2⟩ := data_bit h (by rw [BitVec.le_def]; exact h8) (by rw [BitVec.lt_def]; show c.toNat < 40; omega) hp (q ++ rest)
      obtain ⟨h3, h4⟩ := data_bits_out bs _ q _ _ _ h1 (by omega) (by omega) hq rest
      rw [spiRun_append, List.append_assoc, h2, h4, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨h3, congrArg (o.getLsbD 31 :: ·) (congrArg (· ++ _) (List.map_congr_left fun j hj => ?_))⟩
      have hj := List.mem_range.mp hj
      show (o.extractLsb' 0 31 ++ 0#1).getLsbD (31 - j) = o.getLsbD (31 - (j + 1))
      rw [BitVec.getLsbD_append, if_neg (by omega), BitVec.getLsbD_extractLsb', show decide (31 - j - 1 < 31) = true from decide_eq_true (by omega),
        Bool.true_and, show 0 + (31 - j - 1) = 31 - (j + 1) by omega]

/-- After the command of a read the port asks for nothing more. -/
theorem plain_read : ∀ (bs : List (BitVec 1)) (v : View) (k : Nat), v.cnt = BitVec.ofNat 6 k → 8 ≤ k → k + bs.length < 64 → v.isw = 0#1 →
    (bitsRun bs v).1 = List.replicate (8 * bs.length) none
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, v, k, hk, h8, hl, hw => by
      have hl' : k + 1 + bs.length < 64 := by simp at hl; omega
      have n7 : v.cnt ≠ 7#6 := by rw [hk]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
      have n1 : ¬ v.isw = 1#1 := by rw [hw]; decide
      have hb : (v.bit b).cnt = BitVec.ofNat 6 (k + 1) ∧ (v.bit b).isw = 0#1 := by
        refine ⟨?_, ?_⟩
        · show v.cnt + 1#6 = _; rw [hk]; exact (BitVec.ofNat_add k 1).symm
        · show (if v.cnt = 7#6 then _ else v.isw) = _; rw [if_neg n7, hw]
      have ho : opV v b = none := by
        have hw : v.wr = 0#1 := if_neg (fun h => n1 h.2)
        have hr : v.rd = 0#1 := if_neg n7
        unfold opV; rw [hw, hr]; rfl
      have ih := plain_read bs (v.bit b) (k + 1) hb.1 (by omega) hl' hb.2
      show [none, none, none, none, none, none, none, opV v b] ++ (bitsRun bs (v.bit b)).1 = _
      rw [ih, ho, show ([none, none, none, none, none, none, none, none] : List (Option HostOp)) = List.replicate 8 none from rfl,
        List.replicate_append_replicate]
      congr 1; simp; omega

/-- The bits of a read: the read flag, the address, and 32 zeros while the value comes out. -/
def readBits (a : BitVec 7) : List (BitVec 1) := 0#1 :: (msb a ++ List.replicate 32 0#1)

/-- The clocks of a read on the SPI pins, framed like a write. -/
def readFrame (a : BitVec 7) : List (BitVec 1 × BitVec 1 × BitVec 1) :=
  [(0, 0, 0), (0, 0, 0), (0, 0, 0)] ++ (readBits a).flatMap bitP ++ [(0, 0, 1), (0, 0, 1), (0, 0, 1)]

/-- After the read flag and six address bits, the shift register and the next bit give the flag and
the address. -/
theorem read_addr (a : BitVec 7) (sh : BitVec 31) (F : List (BitVec 1)) (hF : F = [0#1, a.extractLsb' 6 1, a.extractLsb' 5 1, a.extractLsb' 4 1, a.extractLsb' 3 1, a.extractLsb' 2 1, a.extractLsb' 1 1]) :
    (shiftAll sh F).extractLsb' 6 1 = 0#1 ∧ (shiftAll sh F).extractLsb' 0 6 ++ a.extractLsb' 0 1 = a := by
  subst hF; simp only [shiftAll, List.foldl]
  constructor <;> bv_decide

/-- CS_n falls: three clocks later the port waits for the first bit, with MISO low. -/
theorem select_run (r : Spi.Regs) (h : Idle r) {is : List Spi.In} (hp : is.map pinsOf = [(0, 0, 0), (0, 0, 0), (0, 0, 0)]) :
    (∃ o, Port (spiRun is r).2 0#2 0#1 0#6 o 0#1 0#1) ∧ Ready (spiRun is r).2 ∧ (viewOf (spiRun is r).2).cnt = 0#6 ∧
      (spiRun is r).1 = [none, none, none] ∧ ∀ rest, sampled (is ++ rest) r false = sampled rest (spiRun is r).2 false := by
  obtain ⟨i0, is, rfl, p0, hh⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨i1, is, rfl, p1, hh⟩ := List.map_eq_cons_iff.mp hh
  obtain ⟨i2, is, rfl, p2, hh⟩ := List.map_eq_cons_iff.mp hh
  obtain rfl := List.map_eq_nil_iff.mp hh
  obtain ⟨⟨m, hs⟩, r0, w0⟩ := h
  have s1 := (hs.step p0).to (s' := 0#2) (d' := 0#1) (c' := 2#2) (by decide) (by decide) rfl (by decide)
  have s2 := (s1.step p1).to (s' := 0#2) (d' := 0#1) (c' := 0#2) (by decide) (by decide) rfl (by decide)
  have s3 := (s2.step p2).to (s' := 0#2) (d' := 0#1) (c' := 0#2) (by decide) (by decide) rfl (by decide)
  have h1 := spi_off i0 _ (by rw [hs.cs]; decide)
  have h2 := spi_off i1 _ (by rw [s1.cs]; decide)
  have h3 := spi_hold i2 _ (by rw [s2.cs]; decide) (Or.inl (by rw [s2.sck]; decide))
  have m2 : (Spi.next i1 (Spi.next i0 r)).miso = 0#1 := by
    have := s1.cs
    generalize Spi.next i0 r = q at *
    simp only [rtl_net]; bv_decide
  have c2 : (Spi.next i1 (Spi.next i0 r)).bit_cnt = 0#6 := congrArg View.cnt h2.1
  have hP : Port (Spi.next i1 (Spi.next i0 r)) 0#2 0#1 0#6 _ 0#1 0#1 := ⟨s2.sck, s2.sckd, s2.cs, c2, rfl, m2, h2.2.1⟩
  refine ⟨⟨_, hP.quiet p2 (by decide)⟩, ⟨⟨_, Or.inl s3⟩, h3.2.1, h3.2.2⟩, ?_, ?_, fun rest => ?_⟩
  · show (viewOf (Spi.next i2 (Spi.next i1 (Spi.next i0 r)))).cnt = _
    rw [h3.1, h2.1]
  · show [opOf r, opOf (Spi.next i0 r), opOf (Spi.next i1 (Spi.next i0 r))] = _
    rw [opOf_none r r0 w0, opOf_none _ h1.2.1 h1.2.2, opOf_none _ h2.2.1 h2.2.2]
  · unfold sampled
    simp only [List.cons_append, List.nil_append, List.map_cons, misoRun, sampleAtRises.go, (pinsOf_eq p0).1, (pinsOf_eq p1).1, (pinsOf_eq p2).1]
    rfl

/-- CS_n rises: three clocks later the port is at rest. -/
theorem release_run (r : Spi.Regs) (h : Ready r) {is : List Spi.In} (hp : is.map pinsOf = [(0, 0, 1), (0, 0, 1), (0, 0, 1)]) :
    Idle (spiRun is r).2 ∧ (spiRun is r).1 = [none, none, none] ∧ ∀ p, sampled is r p = [] := by
  obtain ⟨j0, is, rfl, q0, ht⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨j1, is, rfl, q1, ht⟩ := List.map_eq_cons_iff.mp ht
  obtain ⟨j2, is, rfl, q2, ht⟩ := List.map_eq_cons_iff.mp ht
  obtain rfl := List.map_eq_nil_iff.mp ht
  obtain ⟨⟨m', hq⟩, r1, w1⟩ := h
  have key : ∃ s d, St r s d m' 0#2 ∧ (s.extractLsb' 1 1 = 0#1 ∨ d = 1#1) ∧
      ((s.extractLsb' 0 1 ++ 0#1).extractLsb' 1 1 = 0#1 ∨ s.extractLsb' 1 1 = 1#1) := by
    rcases hq with hq | hq
    · exact ⟨_, _, hq, by decide, by decide⟩
    · exact ⟨_, _, hq, by decide, by decide⟩
  obtain ⟨s, d, hq, e0, e1⟩ := key
  have t1 := (hq.step q0).to (c' := 1#2) rfl rfl rfl (by decide)
  have t2 := (t1.step q1).to (s' := 0#2) (c' := 3#2) (two s 0#1) rfl rfl (by decide)
  have t3 := (t2.step q2).to (s' := 0#2) (d' := 0#1) (c' := 3#2) (by decide) (by decide) rfl (by decide)
  have k1 := spi_hold j0 _ (by rw [hq.cs]; decide) (by rw [hq.sck, hq.sckd]; exact e0)
  have k2 := spi_hold j1 _ (by rw [t1.cs]; decide) (by rw [t1.sck, t1.sckd]; exact e1)
  have k3 := spi_off j2 _ (by rw [t2.cs]; decide)
  refine ⟨⟨⟨_, t3⟩, k3.2.1, k3.2.2⟩, ?_, fun p => ?_⟩
  · show [opOf r, opOf (Spi.next j0 r), opOf (Spi.next j1 (Spi.next j0 r))] = _
    rw [opOf_none r r1 w1, opOf_none _ k1.2.1 k1.2.2, opOf_none _ k2.2.1 k2.2.2]
  · have e : ∀ {i : Spi.In} {b n : BitVec 1}, pinsOf i = (0, b, n) → i.sck = 0 := fun h => (Prod.mk.inj h).1
    unfold sampled
    simp only [List.map_cons, List.map_nil, misoRun, sampleAtRises.go, e q0, e q1, e q2]
    rfl

/-- **One read frame on the pins is one register read, in its 67th clock, and leaves the port at
rest.** At the forty rising edges of SCK, MISO is eight zeros and then the value that the register
file shows in the clock of the read, the most significant bit first. -/
theorem read_frame (a : BitVec 7) (r : Spi.Regs) (h : Idle r) (is : List Spi.In) (hp : is.map pinsOf = readFrame a) :
    Idle (spiRun is r).2 ∧ (spiRun is r).1 = List.replicate 66 none ++ [some (.read a)] ++ List.replicate 259 none ∧
      ∃ i, is[66]? = some i ∧ sampled is r false = List.replicate 8 false ++ msbBits i.rdata := by
  obtain ⟨F, hF⟩ : ∃ F, F = [0#1, a.extractLsb' 6 1, a.extractLsb' 5 1, a.extractLsb' 4 1, a.extractLsb' 3 1, a.extractLsb' 2 1, a.extractLsb' 1 1] := ⟨_, rfl⟩
  have e : readBits a = F ++ ([a.extractLsb' 0 1] ++ List.replicate 32 0#1) := by rw [hF]; rfl
  unfold readFrame at hp
  rw [e] at hp
  obtain ⟨is, tl, rfl, hp, ht⟩ := List.map_eq_append_iff.mp hp
  obtain ⟨hd, mid, rfl, hh, hm⟩ := List.map_eq_append_iff.mp hp
  rw [List.flatMap_append, List.flatMap_append] at hm
  obtain ⟨m1, mid, rfl, hm1, hm⟩ := List.map_eq_append_iff.mp hm
  obtain ⟨m2, m3, rfl, hm2, hm3⟩ := List.map_eq_append_iff.mp hm
  have hm2 : m2.map pinsOf = bitP (a.extractLsb' 0 1) := by rw [hm2]; exact List.append_nil _
  obtain ⟨⟨o, a1⟩, a2, a3, a4, a5⟩ := select_run r h hh
  generalize hr3 : (spiRun hd r).2 = r3 at *
  -- the first seven bits
  obtain ⟨b1, b2, b3⟩ := bits_eq F r3 m1 a2 hm1
  have lF : F.length = 7 := by rw [hF]; rfl
  rw [plain F (viewOf r3) 0 a3 (by omega) (by omega), lF] at b2 b3
  have c1 : (∃ m, Port (spiRun m1 r3).2 3#2 1#1 7#6 o m 0#1) ∧ ∀ rest, sampled (m1 ++ rest) r3 false =
      List.replicate 7 false ++ sampled rest (spiRun m1 r3).2 true := by
    obtain ⟨p, q, rfl, hp, hq⟩ := List.map_eq_append_iff.mp (show m1.map pinsOf = bitP 0#1 ++ (F.drop 1).flatMap bitP by rw [hm1, hF]; rfl)
    have l1 : (F.drop 1).length = 6 := by rw [List.length_drop, lF]
    refine ⟨?_, fun rest => ?_⟩
    · rw [spiRun_append]
      exact (command_bits _ _ q _ _ _ (first_bit a1 hp [] false).1 (by rw [l1]; rfl) hq []).1
    · rw [spiRun_append, List.append_assoc, (first_bit a1 hp (q ++ rest) false).2,
        (command_bits _ _ q _ _ _ (first_bit a1 hp [] false).1 (by rw [l1]; rfl) hq rest).2, l1]
      rfl
  obtain ⟨⟨m, c1⟩, c2⟩ := c1
  generalize hr7 : (spiRun m1 r3).2 = r7 at *
  -- the eighth
  obtain ⟨d1, d2, d3⟩ := bit8 r7 b1 _ m2 hm2
  obtain ⟨f1, f2⟩ := read_addr a (viewOf r3).sh F hF
  have ho : opV (viewOf r7) (a.extractLsb' 0 1) = some (.read a) := by
    rw [b2]
    have r1 : View.rd ⟨7#6, shiftAll (viewOf r3).sh F, (viewOf r3).isw, (viewOf r3).addr, (viewOf r3).wdata⟩ = 1#1 := by
      show (if (7#6 : BitVec 6) = 7#6 then ~~~((shiftAll (viewOf r3).sh F).extractLsb' 6 1) else 0#1) = 1#1
      rw [if_pos rfl, f1]; decide
    have w0 : View.wr ⟨7#6, shiftAll (viewOf r3).sh F, (viewOf r3).isw, (viewOf r3).addr, (viewOf r3).wdata⟩ = 0#1 :=
      if_neg (fun h => absurd (show (7#6 : BitVec 6) = 39#6 from h.1) (by decide))
    unfold opV
    show (if View.wr ⟨7#6, _, _, _, _⟩ = 1#1 then _ else if View.rd ⟨7#6, _, _, _, _⟩ = 1#1 then _ else _) = _
    rw [w0, r1, if_neg (by decide), if_pos rfl]
    show some (HostOp.read (if (7#6 : BitVec 6) = 7#6 then (shiftAll (viewOf r3).sh F).extractLsb' 0 6 ++ a.extractLsb' 0 1 else (viewOf r3).addr)) = _
    rw [if_pos rfl, f2]
  rw [ho] at d3
  have d3' : (spiRun m2 r7).1 = List.replicate 7 none ++ [some (.read a)] := d3
  have i8 : (viewOf (spiRun m2 r7).2).isw = 0#1 ∧ (viewOf (spiRun m2 r7).2).cnt = 8#6 := by
    rw [d2, b2]
    refine ⟨?_, rfl⟩
    show (if (7#6 : BitVec 6) = 7#6 then (shiftAll (viewOf r3).sh F).extractLsb' 6 1 else (viewOf r3).isw) = 0#1
    rw [if_pos rfl, f1]
  have g := fun rest => read_bit c1 hm2 d3' rest
  generalize hr8 : (spiRun m2 r7).2 = r8 at *
  -- the value
  obtain ⟨k1, k2, k3⟩ := bits_eq (List.replicate 32 0#1) r8 m3 d1 hm3
  rw [plain_read _ _ 8 i8.2 (by omega) (by simp) i8.1, List.length_replicate] at k3
  obtain ⟨t1, t2, t3⟩ := release_run (spiRun m3 r8).2 k1 ht
  have l1 : hd.length = 3 := by have := congrArg List.length hh; simpa using this
  have l2 : m1.length = 56 := by have := congrArg List.length hm1; rw [List.length_map, hF] at this; exact this
  refine ⟨?_, ?_, ?_⟩
  · rw [spiRun_append, spiRun_append, spiRun_append, spiRun_append, hr3, hr7, hr8]; exact t1
  · rw [spiRun_append, spiRun_append, spiRun_append, spiRun_append, hr3, hr7, hr8]
    show ((spiRun hd r).1 ++ ((spiRun m1 r3).1 ++ ((spiRun m2 r7).1 ++ (spiRun m3 r8).1))) ++ (spiRun tl (spiRun m3 r8).2).1 = _
    have e1 : List.replicate 66 (none : Option HostOp) = List.replicate 3 none ++ (List.replicate (8 * 7) none ++ List.replicate 7 none) := by
      rw [List.replicate_append_replicate, List.replicate_append_replicate]
    have e2 : List.replicate 259 (none : Option HostOp) = List.replicate (8 * 32) none ++ List.replicate 3 none := by
      rw [List.replicate_append_replicate]
    rw [a4, b3, d3', k3, t2, e1, e2, show ([none, none, none] : List (Option HostOp)) = List.replicate 3 none from rfl]
    simp only [List.append_assoc]
  · obtain ⟨i7, g1, g2, -⟩ := g []
    have l3 : m2.length = 8 := by have := congrArg List.length hm2; rw [List.length_map] at this; exact this
    refine ⟨i7, ?_, ?_⟩
    · rw [List.getElem?_append_left (by simp only [List.length_append]; omega), List.getElem?_append_right (by omega), l1,
        List.getElem?_append_right (by omega), l2, List.getElem?_append_left (by omega)]
      exact g1
    · obtain ⟨j, g1', g2', g3⟩ := g (m3 ++ tl)
      rw [show hd ++ (m1 ++ (m2 ++ m3)) ++ tl = hd ++ (m1 ++ (m2 ++ (m3 ++ tl))) by simp only [List.append_assoc], a5, c2, g3,
        (data_bits_out _ r8 m3 _ _ _ g2 (by decide) (by rw [List.length_replicate]; rfl) hm3 tl).2, t3, List.length_replicate, List.append_nil]
      rfl

end Rtl.Chip
