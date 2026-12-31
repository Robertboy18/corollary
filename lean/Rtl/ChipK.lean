import Rtl.ChipJ
set_option linter.all false

/-!
# One SPI write, one register update

`writeFrame` is the waveform of a write, clock by clock: CS_n goes low, 40 bits follow at eight
clocks each, and CS_n goes high again. `frame_eq` says that the SPI port makes exactly one register
write out of it, in clock 323 of the frame and with the address and the value that were sent, and
that it's at rest afterwards.
-/

namespace Rtl.Chip
open Corollary

/-- The levels of the host's three SPI pins in one clock: SCK, MOSI and CS_n. -/
def pinsOf (i : Spi.In) : BitVec 1 × BitVec 1 × BitVec 1 := (i.sck, i.mosi, i.cs_n)

/-- The SPI port by itself: what it asks for on every clock, and its registers at the end. -/
def spiRun : List Spi.In → Spi.Regs → List (Option HostOp) × Spi.Regs
  | [], r => ([], r)
  | i :: is, r => let q := spiRun is (Spi.next i r); (opOf r :: q.1, q.2)

/-- Over two stretches of input, the SPI port does what it does over the first one, and then what it
does over the second one from where it has ended. -/
theorem spiRun_append : ∀ (a b : List Spi.In) (r : Spi.Regs),
    spiRun (a ++ b) r = ((spiRun a r).1 ++ (spiRun b (spiRun a r).2).1, (spiRun b (spiRun a r).2).2)
  | [], _, _ => rfl
  | i :: is, b, r => by
      show (opOf r :: (spiRun (is ++ b) (Spi.next i r)).1, (spiRun (is ++ b) (Spi.next i r)).2) = _
      rw [spiRun_append is b]; rfl

/-- Without a strobe the port asks for nothing. -/
theorem opOf_none (r : Spi.Regs) (h1 : r.rd_strobe = 0#1) (h2 : r.wr_strobe = 0#1) : opOf r = none := by
  unfold opOf; rw [if_neg (by rw [h2]; decide), if_neg (by rw [h1]; decide)]

/-- What is in the port's synchronizers: `s` for SCK and `d` behind it, `m` for MOSI, `c` for CS_n. -/
structure St (r : Spi.Regs) (s : BitVec 2) (d : BitVec 1) (m c : BitVec 2) : Prop where
  sck : r.sck_s = s
  sckd : r.sck_d = d
  mosi : r.mosi_s = m
  cs : r.cs_s = c

/-- In a clock with the levels `x`, `b` and `n` on SCK, MOSI and CS_n, every synchronizer moves on
by one place and takes in its new level. -/
theorem St.step {r : Spi.Regs} {s : BitVec 2} {d : BitVec 1} {m c : BitVec 2} (h : St r s d m c) {i : Spi.In} {x b n : BitVec 1}
    (hi : pinsOf i = (x, b, n)) :
    St (Spi.next i r) (s.extractLsb' 0 1 ++ x) (s.extractLsb' 1 1) (m.extractLsb' 0 1 ++ b) (c.extractLsb' 0 1 ++ n) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj hi
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := spi_sync i r
  exact ⟨by rw [e1, a1, h1], by rw [e2, a1], by rw [e3, a3, h2], by rw [e4, a4, h3]⟩

/-- Between two bits: selected, no edge on its way, no strobe. -/
def Ready (r : Spi.Regs) : Prop :=
  (∃ m, St r 0#2 0#1 m 0#2 ∨ St r 3#2 1#1 m 0#2) ∧ r.rd_strobe = 0#1 ∧ r.wr_strobe = 0#1

/-- What the port asks for after bit `b`. -/
def opV (v : View) (b : BitVec 1) : Option HostOp :=
  if v.wr = 1#1 then some (.write (v.bit b).addr (v.bit b).wdata) else if v.rd = 1#1 then some (.read (v.bit b).addr) else none

/-- One bit on the pins: SCK low for four clocks, then high for four. -/
def bitP (b : BitVec 1) : List (BitVec 1 × BitVec 1 × BitVec 1) :=
  [(0, b, 0), (0, b, 0), (0, b, 0), (0, b, 0), (1, b, 0), (1, b, 0), (1, b, 0), (1, b, 0)]

/-- What `St` says of the synchronizers, with equal contents in the place of the ones that it names. -/
theorem St.to {r : Spi.Regs} {s s' : BitVec 2} {d d' : BitVec 1} {m m' c c' : BitVec 2} (h : St r s d m c) (e1 : s = s')
    (e2 : d = d') (e3 : m = m') (e4 : c = c') : St r s' d' m' c' := by subst e1 e2 e3 e4; exact h

/-- Two clocks with the level `b` fill a synchronizer with it. -/
theorem two (m : BitVec 2) (b : BitVec 1) : (m.extractLsb' 0 1 ++ b : BitVec 2).extractLsb' 0 1 ++ b = (b ++ b : BitVec 2) := by
  revert m b; decide
/-- A synchronizer that is full of the level `b` stays so in one more clock with `b`. -/
theorem bb (b : BitVec 1) : (b ++ b : BitVec 2).extractLsb' 0 1 ++ b = (b ++ b : BitVec 2) := by revert b; decide

/-- What comes out of a synchronizer that is full of the level `b` is `b`. -/
theorem b1of (b : BitVec 1) : (b ++ b : BitVec 2).extractLsb' 1 1 = b := by revert b; decide

/-- **One bit, eight clocks.** The port receives that bit, and if it asks for something, it does so
in the last of them. -/
theorem bit8 (r : Spi.Regs) (h : Ready r) (b : BitVec 1) (is : List Spi.In) (hp : is.map pinsOf = bitP b) :
    Ready (spiRun is r).2 ∧ viewOf (spiRun is r).2 = (viewOf r).bit b ∧
      (spiRun is r).1 = [none, none, none, none, none, none, none, opV (viewOf r) b] := by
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
  obtain ⟨⟨m, hs⟩, r0, w0⟩ := h
  have key : ∃ s d, St r s d m 0#2 ∧ (s.extractLsb' 1 1 = 0#1 ∨ d = 1#1) ∧
      ((s.extractLsb' 0 1 ++ 0#1).extractLsb' 1 1 = 0#1 ∨ s.extractLsb' 1 1 = 1#1) := by
    rcases hs with hs | hs
    · exact ⟨_, _, hs, by decide, by decide⟩
    · exact ⟨_, _, hs, by decide, by decide⟩
  obtain ⟨s, d, hs, e0, e1⟩ := key
  have c0 : (0#2).extractLsb' 0 1 ++ (0 : BitVec 1) = 0#2 := by decide
  have s1 := (hs.step p0).to rfl rfl rfl c0
  have s2 := (s1.step p1).to (two s 0#1) rfl (two m b) c0
  have s3 := (s2.step p2).to (s' := 0#2) (by decide) rfl (bb b) c0
  have s4 := (s3.step p3).to (s' := 0#2) (d' := 0#1) (by decide) (by decide) (bb b) c0
  have s5 := (s4.step p4).to (s' := 1#2) (d' := 0#1) (by decide) (by decide) (bb b) c0
  have s6 := (s5.step p5).to (s' := 3#2) (d' := 0#1) (by decide) (by decide) (bb b) c0
  have s7 := (s6.step p6).to (s' := 3#2) (d' := 1#1) (by decide) (by decide) (bb b) c0
  have s8 := (s7.step p7).to (s' := 3#2) (d' := 1#1) (by decide) (by decide) (bb b) c0
  have h1 := spi_hold i0 _ (by rw [hs.cs]; decide) (by rw [hs.sck, hs.sckd]; exact e0)
  have h2 := spi_hold i1 _ (by rw [s1.cs]; decide) (by rw [s1.sck, s1.sckd]; exact e1)
  have h3 := spi_hold i2 _ (by rw [s2.cs]; decide) (Or.inl (by rw [s2.sck]; decide))
  have h4 := spi_hold i3 _ (by rw [s3.cs]; decide) (Or.inl (by rw [s3.sck]; decide))
  have h5 := spi_hold i4 _ (by rw [s4.cs]; decide) (Or.inl (by rw [s4.sck]; decide))
  have h6 := spi_hold i5 _ (by rw [s5.cs]; decide) (Or.inl (by rw [s5.sck]; decide))
  have h7 := spi_rise i6 _ (by rw [s6.cs]; decide) (by rw [s6.sck]; decide) s6.sckd
  have h8 := spi_hold i7 _ (by rw [s7.cs]; decide) (Or.inr s7.sckd)
  rw [s6.mosi, b1of, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1] at h7
  refine ⟨⟨⟨_, Or.inr s8⟩, h8.2.1, h8.2.2⟩, h8.1.trans h7.1, ?_⟩
  have h7' : opOf (Spi.next i6 (Spi.next i5 (Spi.next i4 (Spi.next i3 (Spi.next i2 (Spi.next i1 (Spi.next i0 r))))))) = opV (viewOf r) b := by
    unfold opOf opV; rw [h7.2.1, h7.2.2, ← h7.1]; rfl
  show [opOf r, opOf (Spi.next i0 r), opOf (Spi.next i1 (Spi.next i0 r)), _, _, _, _, _] = _
  rw [opOf_none r r0 w0, opOf_none _ h1.2.1 h1.2.2, opOf_none _ h2.2.1 h2.2.2, opOf_none _ h3.2.1 h3.2.2,
    opOf_none _ h4.2.1 h4.2.2, opOf_none _ h5.2.1 h5.2.2, opOf_none _ h6.2.1 h6.2.2, h7']

/-! ## Forty bits -/

/-- Bits received one after the other: what the port asks for, and the view at the end. -/
def bitsRun : List (BitVec 1) → View → List (Option HostOp) × View
  | [], v => ([], v)
  | b :: bs, v => let q := bitsRun bs (v.bit b); ([none, none, none, none, none, none, none, opV v b] ++ q.1, q.2)

/-- When any number of bits come in at the pins, the port asks for what `bitsRun` says and ends with
the same view. -/
theorem bits_eq : ∀ (bs : List (BitVec 1)) (r : Spi.Regs) (is : List Spi.In), Ready r → is.map pinsOf = bs.flatMap bitP →
    Ready (spiRun is r).2 ∧ viewOf (spiRun is r).2 = (bitsRun bs (viewOf r)).2 ∧ (spiRun is r).1 = (bitsRun bs (viewOf r)).1
  | [], r, is, h, hp => by
      obtain rfl := List.map_eq_nil_iff.mp hp
      exact ⟨h, rfl, rfl⟩
  | b :: bs, r, is, h, hp => by
      obtain ⟨p, q, rfl, hp, hq⟩ := List.map_eq_append_iff.mp (show is.map pinsOf = bitP b ++ bs.flatMap bitP from hp)
      obtain ⟨a1, a2, a3⟩ := bit8 r h b p hp
      obtain ⟨b1, b2, b3⟩ := bits_eq bs _ q a1 hq
      rw [spiRun_append]
      refine ⟨b1, ?_, ?_⟩
      · show viewOf _ = _; rw [b2, a2]; rfl
      · show _ ++ _ = _; rw [b3, a3, a2]; rfl

/-- The bits of `x`, the most significant one first. -/
def msb {n : Nat} (x : BitVec n) : List (BitVec 1) := (List.range n).map fun j => x.extractLsb' (n - 1 - j) 1

/-- The 40 bits of a write: the write flag, the address, the value. -/
def writeBits (a : BitVec 7) (v : Word) : List (BitVec 1) := 1#1 :: (msb a ++ msb v)

/-- The shift register after the bits `bs`. -/
def shiftAll (sh : BitVec 31) (bs : List (BitVec 1)) : BitVec 31 := bs.foldl (fun s b => s.extractLsb' 0 30 ++ b) sh

/-- The port asks for nothing except after the eighth and the fortieth bit. -/
theorem plain : ∀ (bs : List (BitVec 1)) (v : View) (k : Nat), v.cnt = BitVec.ofNat 6 k → k + bs.length < 64 →
    (∀ j, j < bs.length → k + j ≠ 7 ∧ k + j ≠ 39) →
    bitsRun bs v = (List.replicate (8 * bs.length) none,
      { v with cnt := BitVec.ofNat 6 (k + bs.length), sh := shiftAll v.sh bs })
  | [], v, k, hk, _, _ => by
      obtain ⟨c, sh, i, a, w⟩ := v
      dsimp only at hk; subst hk; rfl
  | b :: bs, v, k, hk, hl, hn => by
      have hl' : k + 1 + bs.length < 64 := by simp at hl; omega
      have h0 := hn 0 (by simp)
      have n7 : v.cnt ≠ 7#6 := by rw [hk]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
      have n39 : v.cnt ≠ 39#6 := by rw [hk]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
      have hb : v.bit b = { v with cnt := v.cnt + 1#6, sh := v.sh.extractLsb' 0 30 ++ b } := by
        unfold View.bit; rw [if_neg n7, if_neg n7, if_neg (fun h => n39 h.1)]
      have ho : opV v b = none := by
        have hw : v.wr = 0#1 := if_neg (fun h => n39 h.1)
        have hr : v.rd = 0#1 := if_neg n7
        unfold opV; rw [hw, hr]; rfl
      have ih := plain bs (v.bit b) (k + 1) (by rw [hb, hk]; exact (BitVec.ofNat_add k 1).symm) hl'
        (fun j hj => by have := hn (j + 1) (by simp; omega); omega)
      show ([none, none, none, none, none, none, none, opV v b] ++ (bitsRun bs (v.bit b)).1, (bitsRun bs (v.bit b)).2) = _
      rw [ih, ho, hb]
      refine Prod.ext ?_ ?_
      · show [none, none, none, none, none, none, none, none] ++ List.replicate (8 * bs.length) none = _
        rw [show ([none, none, none, none, none, none, none, none] : List (Option HostOp)) = List.replicate 8 none from rfl,
          List.replicate_append_replicate]
        congr 1; simp; omega
      · refine view_ext ?_ rfl rfl rfl rfl
        show BitVec.ofNat 6 (k + 1 + bs.length) = BitVec.ofNat 6 (k + (bs.length + 1))
        congr 1; omega

/-- Two groups of bits in a row do what the first one does, and then what the second one does from
where the first has ended. -/
theorem bitsRun_append : ∀ (a b : List (BitVec 1)) (v : View),
    bitsRun (a ++ b) v = ((bitsRun a v).1 ++ (bitsRun b (bitsRun a v).2).1, (bitsRun b (bitsRun a v).2).2)
  | [], _, _ => rfl
  | x :: xs, b, v => by
      show ([none, none, none, none, none, none, none, opV v x] ++ (bitsRun (xs ++ b) (v.bit x)).1, (bitsRun (xs ++ b) (v.bit x)).2) = _
      rw [bitsRun_append xs b]; simp [bitsRun]

/-- After the write flag and six address bits, the shift register and the next bit give the flag and
the address. -/
theorem addr_bits (a : BitVec 7) (sh : BitVec 31) (F : List (BitVec 1)) (hF : F = [1#1, a.extractLsb' 6 1, a.extractLsb' 5 1, a.extractLsb' 4 1, a.extractLsb' 3 1, a.extractLsb' 2 1, a.extractLsb' 1 1]) :
    (shiftAll sh F).extractLsb' 6 1 = 1#1 ∧ (shiftAll sh F).extractLsb' 0 6 ++ a.extractLsb' 0 1 = a := by
  subst hF; simp only [shiftAll, List.foldl]
  constructor <;> bv_decide
/-- After 31 data bits, the shift register and the last bit give the value. -/
theorem data_bits (v : Word) (sh : BitVec 31) (G : List (BitVec 1)) (hG : G = [v.extractLsb' 31 1, v.extractLsb' 30 1, v.extractLsb' 29 1, v.extractLsb' 28 1, v.extractLsb' 27 1, v.extractLsb' 26 1, v.extractLsb' 25 1, v.extractLsb' 24 1, v.extractLsb' 23 1, v.extractLsb' 22 1, v.extractLsb' 21 1, v.extractLsb' 20 1, v.extractLsb' 19 1, v.extractLsb' 18 1, v.extractLsb' 17 1, v.extractLsb' 16 1, v.extractLsb' 15 1, v.extractLsb' 14 1, v.extractLsb' 13 1, v.extractLsb' 12 1, v.extractLsb' 11 1, v.extractLsb' 10 1, v.extractLsb' 9 1, v.extractLsb' 8 1, v.extractLsb' 7 1, v.extractLsb' 6 1, v.extractLsb' 5 1, v.extractLsb' 4 1, v.extractLsb' 3 1, v.extractLsb' 2 1, v.extractLsb' 1 1]) :
    shiftAll sh G ++ v.extractLsb' 0 1 = v := by
  subst hG; simp only [shiftAll, List.foldl]
  bv_decide

/-- **The 40 bits of a write make one register write, with the last bit.** -/
theorem write_bits (a : BitVec 7) (v : Word) (w : View) (hw : w.cnt = 0#6) :
    (bitsRun (writeBits a v) w).1 = List.replicate 319 none ++ [some (.write a v)] ∧ (bitsRun (writeBits a v) w).2.cnt = 40#6 := by
  obtain ⟨F, hF⟩ : ∃ F, F = [1#1, a.extractLsb' 6 1, a.extractLsb' 5 1, a.extractLsb' 4 1, a.extractLsb' 3 1, a.extractLsb' 2 1, a.extractLsb' 1 1] := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = [v.extractLsb' 31 1, v.extractLsb' 30 1, v.extractLsb' 29 1, v.extractLsb' 28 1, v.extractLsb' 27 1, v.extractLsb' 26 1, v.extractLsb' 25 1, v.extractLsb' 24 1, v.extractLsb' 23 1, v.extractLsb' 22 1, v.extractLsb' 21 1, v.extractLsb' 20 1, v.extractLsb' 19 1, v.extractLsb' 18 1, v.extractLsb' 17 1, v.extractLsb' 16 1, v.extractLsb' 15 1, v.extractLsb' 14 1, v.extractLsb' 13 1, v.extractLsb' 12 1, v.extractLsb' 11 1, v.extractLsb' 10 1, v.extractLsb' 9 1, v.extractLsb' 8 1, v.extractLsb' 7 1, v.extractLsb' 6 1, v.extractLsb' 5 1, v.extractLsb' 4 1, v.extractLsb' 3 1, v.extractLsb' 2 1, v.extractLsb' 1 1] := ⟨_, rfl⟩
  have lF : F.length = 7 := by rw [hF]; rfl
  have lG : G.length = 31 := by rw [hG]; rfl
  have e : writeBits a v = F ++ ([a.extractLsb' 0 1] ++ (G ++ [v.extractLsb' 0 1])) := by rw [hF, hG]; rfl
  have p1 : bitsRun F w = (List.replicate 56 none, ⟨7#6, shiftAll w.sh F, w.isw, w.addr, w.wdata⟩) := by
    rw [plain F w 0 hw (by omega) (by omega), lF]
  obtain ⟨a1, a2⟩ := addr_bits a w.sh F hF
  have p2 : bitsRun [a.extractLsb' 0 1] ⟨7#6, shiftAll w.sh F, w.isw, w.addr, w.wdata⟩ =
      (List.replicate 8 none, ⟨8#6, (shiftAll w.sh F).extractLsb' 0 30 ++ a.extractLsb' 0 1, 1#1, a, w.wdata⟩) := by
    have r0 : View.rd ⟨7#6, shiftAll w.sh F, w.isw, w.addr, w.wdata⟩ = 0#1 := by
      show (if (7#6 : BitVec 6) = 7#6 then ~~~((shiftAll w.sh F).extractLsb' 6 1) else 0#1) = 0#1
      rw [if_pos rfl, a1]; decide
    have ne : ¬ ((7#6 : BitVec 6) = 39#6) := by decide
    have w0 : View.wr ⟨7#6, shiftAll w.sh F, w.isw, w.addr, w.wdata⟩ = 0#1 := by
      show (if (7#6 : BitVec 6) = 39#6 ∧ w.isw = 1#1 then 1#1 else 0#1) = 0#1
      rw [if_neg (fun h => ne h.1)]
    have b0 : View.bit ⟨7#6, shiftAll w.sh F, w.isw, w.addr, w.wdata⟩ (a.extractLsb' 0 1) =
        ⟨8#6, (shiftAll w.sh F).extractLsb' 0 30 ++ a.extractLsb' 0 1, 1#1, a, w.wdata⟩ := by
      refine view_ext rfl rfl ?_ ?_ ?_
      · show (if (7#6 : BitVec 6) = 7#6 then (shiftAll w.sh F).extractLsb' 6 1 else w.isw) = 1#1; rw [if_pos rfl, a1]
      · show (if (7#6 : BitVec 6) = 7#6 then (shiftAll w.sh F).extractLsb' 0 6 ++ a.extractLsb' 0 1 else w.addr) = a; rw [if_pos rfl, a2]
      · show (if (7#6 : BitVec 6) = 39#6 ∧ w.isw = 1#1 then shiftAll w.sh F ++ a.extractLsb' 0 1 else w.wdata) = w.wdata
        rw [if_neg (fun h => ne h.1)]
    show ([none, none, none, none, none, none, none, opV _ _] ++ [], View.bit _ _) = _
    have o0 : opV ⟨7#6, shiftAll w.sh F, w.isw, w.addr, w.wdata⟩ (a.extractLsb' 0 1) = none := by unfold opV; rw [w0, r0]; rfl
    rw [o0, b0]; rfl
  generalize (shiftAll w.sh F).extractLsb' 0 30 ++ a.extractLsb' 0 1 = s8 at p2
  have p3 : bitsRun G ⟨8#6, s8, 1#1, a, w.wdata⟩ = (List.replicate 248 none, ⟨39#6, shiftAll s8 G, 1#1, a, w.wdata⟩) := by
    rw [plain G _ 8 rfl (by omega) (by omega), lG]
  have d := data_bits v s8 G hG
  have p4 : bitsRun [v.extractLsb' 0 1] ⟨39#6, shiftAll s8 G, 1#1, a, w.wdata⟩ =
      ([none, none, none, none, none, none, none, some (.write a v)], ⟨40#6, (shiftAll s8 G).extractLsb' 0 30 ++ v.extractLsb' 0 1, 1#1, a, v⟩) := by
    have w1 : View.wr ⟨39#6, shiftAll s8 G, 1#1, a, w.wdata⟩ = 1#1 := if_pos ⟨rfl, rfl⟩
    have b0 : View.bit ⟨39#6, shiftAll s8 G, 1#1, a, w.wdata⟩ (v.extractLsb' 0 1) =
        ⟨40#6, (shiftAll s8 G).extractLsb' 0 30 ++ v.extractLsb' 0 1, 1#1, a, v⟩ := by
      have ne : ¬ ((39#6 : BitVec 6) = 7#6) := by decide
      refine view_ext rfl rfl ?_ ?_ ?_
      · show (if (39#6 : BitVec 6) = 7#6 then (shiftAll s8 G).extractLsb' 6 1 else 1#1) = 1#1; rw [if_neg ne]
      · show (if (39#6 : BitVec 6) = 7#6 then (shiftAll s8 G).extractLsb' 0 6 ++ v.extractLsb' 0 1 else a) = a; rw [if_neg ne]
      · show (if (39#6 : BitVec 6) = 39#6 ∧ (1#1 : BitVec 1) = 1#1 then shiftAll s8 G ++ v.extractLsb' 0 1 else w.wdata) = v
        rw [if_pos ⟨rfl, rfl⟩, d]
    have o0 : opV ⟨39#6, shiftAll s8 G, 1#1, a, w.wdata⟩ (v.extractLsb' 0 1) = some (.write a v) := by
      unfold opV; rw [w1, b0]; rfl
    show ([none, none, none, none, none, none, none, opV _ _] ++ [], View.bit _ _) = _
    rw [o0, b0]; rfl
  rw [e, bitsRun_append, p1]; dsimp only
  rw [bitsRun_append, p2]; dsimp only
  rw [bitsRun_append, p3]; dsimp only
  rw [p4]
  refine ⟨?_, rfl⟩
  dsimp only
  rw [show ([none, none, none, none, none, none, none, some (.write a v)] : List (Option HostOp)) = List.replicate 7 none ++ [some (.write a v)] from rfl]
  simp only [← List.append_assoc, List.replicate_append_replicate]

/-- The clocks of a write on the SPI pins: CS_n falls, three clocks later come 40 bits of eight
clocks each, and then CS_n is high for three clocks. -/
def writeFrame (a : BitVec 7) (v : Word) : List (BitVec 1 × BitVec 1 × BitVec 1) :=
  [(0, 0, 0), (0, 0, 0), (0, 0, 0)] ++ (writeBits a v).flatMap bitP ++ [(0, 0, 1), (0, 0, 1), (0, 0, 1)]

/-- The port at rest: not selected, SCK low, no strobe. -/
def Idle (r : Spi.Regs) : Prop := (∃ m, St r 0#2 0#1 m 3#2) ∧ r.rd_strobe = 0#1 ∧ r.wr_strobe = 0#1

/-- **One write frame on the pins is one register write, in its 323rd clock, and leaves the port at
rest.** -/
theorem frame_eq (a : BitVec 7) (v : Word) (r : Spi.Regs) (h : Idle r) (is : List Spi.In) (hp : is.map pinsOf = writeFrame a v) :
    Idle (spiRun is r).2 ∧ (spiRun is r).1 = List.replicate 322 none ++ [some (.write a v)] ++ [none, none, none] := by
  unfold writeFrame at hp
  obtain ⟨is, tl, rfl, hp, ht⟩ := List.map_eq_append_iff.mp hp
  obtain ⟨hd, mid, rfl, hh, hm⟩ := List.map_eq_append_iff.mp hp
  -- CS_n falls
  obtain ⟨i0, is, rfl, p0, hh⟩ := List.map_eq_cons_iff.mp hh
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
  have rd : Ready (spiRun [i0, i1, i2] r).2 := ⟨⟨_, Or.inl s3⟩, h3.2.1, h3.2.2⟩
  have cn : (viewOf (spiRun [i0, i1, i2] r).2).cnt = 0#6 := by
    show (viewOf (Spi.next i2 (Spi.next i1 (Spi.next i0 r)))).cnt = _
    rw [h3.1, h2.1]
  have o3 : (spiRun [i0, i1, i2] r).1 = [none, none, none] := by
    show [opOf r, opOf (Spi.next i0 r), opOf (Spi.next i1 (Spi.next i0 r))] = _
    rw [opOf_none r r0 w0, opOf_none _ h1.2.1 h1.2.2, opOf_none _ h2.2.1 h2.2.2]
  obtain ⟨b1, b2, b3⟩ := bits_eq _ _ mid rd hm
  obtain ⟨c1, c2⟩ := write_bits a v _ cn
  rw [spiRun_append, spiRun_append]; dsimp only
  generalize (spiRun mid (spiRun [i0, i1, i2] r).2).2 = q at *
  -- CS_n rises
  obtain ⟨j0, is, rfl, q0, ht⟩ := List.map_eq_cons_iff.mp ht
  obtain ⟨j1, is, rfl, q1, ht⟩ := List.map_eq_cons_iff.mp ht
  obtain ⟨j2, is, rfl, q2, ht⟩ := List.map_eq_cons_iff.mp ht
  obtain rfl := List.map_eq_nil_iff.mp ht
  obtain ⟨⟨m', hq⟩, r1, w1⟩ := b1
  have key : ∃ s d, St q s d m' 0#2 ∧ (s.extractLsb' 1 1 = 0#1 ∨ d = 1#1) ∧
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
  refine ⟨⟨⟨_, t3⟩, k3.2.1, k3.2.2⟩, ?_⟩
  have o4 : (spiRun [j0, j1, j2] q).1 = [none, none, none] := by
    show [opOf q, opOf (Spi.next j0 q), opOf (Spi.next j1 (Spi.next j0 q))] = _
    rw [opOf_none q r1 w1, opOf_none _ k1.2.1 k1.2.2, opOf_none _ k2.2.1 k2.2.2]
  rw [o3, o4, b3, c1]
  rw [show ([none, none, none] : List (Option HostOp)) = List.replicate 3 none from rfl]
  simp only [← List.append_assoc, List.replicate_append_replicate]

end Rtl.Chip
