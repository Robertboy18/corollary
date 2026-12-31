import Corollary.Lanes.Check
import Corollary.Programs.Can
import Corollary.Programs.Crc
import Corollary.Programs.Usb

/-!
# Checking the CRC unit

A CRC is a short checksum that a sender appends to a message so that the receiver notices broken
bits. Each state machine has a register that can work one out as the bits go by. These theorems are
about that register, run through the whole chip model: the streaming firmware of
`Corollary.Programs.Crc` is loaded, the host writes the start value, pushes bytes and reads the
register back.

* For seven CRCs from the published catalogue, both bit orders and widths from 5 to 32 bits, the
  usual check string `123456789` gives the catalogue's check value (`crc_unit_*`).
* For every pair of bytes the unit set up as CRC-16/USB agrees with `crc16`, the function that the
  USB encoder uses, and set up as CRC-15/CAN with `crc15`, the one that the CAN encoder uses
  (`crc_unit_matches_usb`, `crc_unit_matches_can`).

Lean's kernel evaluates both: one run of the packed model of `Corollary.Lanes` for each check
string, and for each of the two encoders one run with a lane for every one of the 65,536 pairs.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runFeed ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- What is in the CRC register after `bytes` have gone through the streaming firmware for `c`. -/
def crcOnChip (c : CrcSpec) (bytes : List (BitVec 8)) : Word :=
  let st := (loaded crcSm (crcStream c)).hostWrite (Reg.smCrc crcSm) c.init
  let st := enable st (1 <<< crcSm)
  let (_, st, _) := runFeed st crcSm (bytes.map (crcByteWord c)) (constEnv 0) (10 * bytes.length + 20)
  (st.sm crcSm).crc

/-- The chip with the streaming firmware for `c`, the start value in its CRC register. -/
def crcStart (c : CrcSpec) : ChipState :=
  enable ((loaded crcSm (crcStream c)).hostWrite (Reg.smCrc crcSm) c.init) (1 <<< crcSm)

/-- If one evaluation of the packed chip model passes its check, `v` is the CRC that the chip gives
for `bytes`. -/
theorem crcOnChip_of_check {c : CrcSpec} {bytes : List (BitVec 8)} {v : Word} (hF : (crcStart c).sms.size = numSM)
    (h : Lanes.check (2 ^ 0) (crcStart c) (fun _ => [(0, 0)]) (fun _ => 10 * bytes.length + 20)
      [[(10 * bytes.length + 20, 0)]] (Lanes.feeds (crcStart c) 0 (fun _ : BitVec 0 => bytes.map (crcByteWord c)) [bytes.length] .stim)
      (List.range (2 ^ 0)) (fun _ _ x => c.result (x.st.sm crcSm).crc == v) = true) : c.result (crcOnChip c bytes) = v := by
  obtain ⟨_, -, -, h⟩ := Lanes.feed_all (N := fun _ => 10 * bytes.length + 20) (sched := fun _ => [(0, 0)])
    (P := fun _ _ st _ => c.result (st.sm crcSm).crc == v) (env := fun _ => constEnv 0) hF h (fun _ => rfl) 0
  exact eq_of_beq h

/-- CRC-32, the one of Ethernet and zip files, gives its catalogue value for `123456789`. -/
theorem crc_unit_crc32 : crc32.result (crcOnChip crc32 checkString) = 0xCBF43926 :=
  crcOnChip_of_check (by decide +kernel) (by decide +kernel)
/-- CRC-16/USB, which is in every USB data packet, gives its catalogue value. -/
theorem crc_unit_crc16_usb : crc16Usb.result (crcOnChip crc16Usb checkString) = 0xB4C8 :=
  crcOnChip_of_check (by decide +kernel) (by decide +kernel)
/-- CRC-16/MODBUS, of the Modbus industrial protocol, gives its catalogue value. -/
theorem crc_unit_crc16_modbus : crc16Modbus.result (crcOnChip crc16Modbus checkString) = 0x4B37 :=
  crcOnChip_of_check (by decide +kernel) (by decide +kernel)
/-- CRC-5/USB, which is in every USB token packet, gives its catalogue value. -/
theorem crc_unit_crc5_usb : crc5Usb.result (crcOnChip crc5Usb checkString) = 0x19 :=
  crcOnChip_of_check (by decide +kernel) (by decide +kernel)
/-- CRC-15/CAN, which is in every CAN frame, gives its catalogue value. -/
theorem crc_unit_crc15_can : crc15Can.result (crcOnChip crc15Can checkString) = 0x059E :=
  crcOnChip_of_check (by decide +kernel) (by decide +kernel)
/-- CRC-8/SMBUS, the packet error code of SMBus, gives its catalogue value. -/
theorem crc_unit_crc8_smbus : crc8Smbus.result (crcOnChip crc8Smbus checkString) = 0xF4 :=
  crcOnChip_of_check (by decide +kernel) (by decide +kernel)
/-- CRC-7/MMC, which is in the commands of SD and MMC cards, gives its catalogue value. -/
theorem crc_unit_crc7_mmc : crc7Mmc.result (crcOnChip crc7Mmc checkString) = 0x75 :=
  crcOnChip_of_check (by decide +kernel) (by decide +kernel)

/-! ## Every pair of bytes at once -/

section Pairs

open Lanes

/-- The CRC register in every lane, after the bits that stand in the lowest bit of the lanes of
`vs`. -/
def feedAll (u : Nat) (cfg : SMConfig) : List Nat → Nat → Nat
  | [], crc => crc
  | v :: vs, crc => force (Lanes.crcFeed u cfg true 1 v crc) fun crc => feedAll u cfg vs crc

/-- In each lane, `feedAll` does what `crcStep` does with that lane's bits. -/
theorem get_feedAll {n i : Nat} (hi : i < n) (cfg : SMConfig) : ∀ (vs : List Nat) (crc : Nat),
    get 32 (feedAll (ones n) cfg vs crc) i =
      (vs.map fun v => flag v i).foldl (crcStep cfg.shift.crcRight cfg.crcPoly) (get 32 crc i)
  | [], _ => rfl
  | v :: vs, crc => by
      rw [feedAll, force_eq, get_feedAll hi cfg vs, get_crcFeed hi, List.map_cons, List.foldl_cons,
        flag_eq_get (by decide : 0 < 32) v]
      rfl

/-- The bits of the byte that starts at bit `s` of the lane number, in the order the unit takes
them. -/
def crcColumns (c : CrcSpec) (X s : Nat) : List Nat :=
  (List.range 8).map fun j => X >>> (s + if c.right then j else 7 - j)

/-- The bits of a byte in the order the unit takes them. -/
def crcBits (c : CrcSpec) (b : BitVec 8) : List Bool := if c.right then lsbBits b else msbBits b

/-- Whether a thread has all the lanes `u` and the CRC registers `ref`. -/
def crcFinal (u ref : Nat) (ts : List Thread) (_ : List (Nat × Nat × Nat)) : Bool :=
  ts.any fun t => t.lanes == u && t.chip.m0.crc == ref

/-- The run over `2 ^ k` pairs of bytes: lane `256 * a + b` feeds `a` and then `b`, and the CRC
registers at the end are what the bits alone give. -/
def crcPairs (c : CrcSpec) (k : Nat) : Bool :=
  force (laneIds k).1 fun X => force (laneIds k).2 fun u =>
  force (shr u X 8) fun A => force (X &&& rep u (0xFF : Word)) fun B =>
  force (if c.right then A else shl u A 24) fun A' => force (if c.right then B else shl u B 24) fun B' =>
  (Chip.of u (crcStart c)).norm fun chip =>
  runOver u (crcStart c) (program (crcStart c)) [(40, 0)] 0 [⟨u, chip, .stim, .feed 0 [A', B']⟩] []
    (crcFinal u (feedAll u ((crcStart c).cfg 0) (crcColumns c X 8 ++ crcColumns c X 0) (rep u c.init)))

-- only the kernel evaluates it
attribute [irreducible] crcPairs

/-- The high byte of a 16-bit pair is `a`. -/
theorem high_byte (a b : BitVec 8) : BitVec.ofNat 32 (a ++ b).toNat >>> 8 = a.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, show ¬ 8 + j < 8 by omega, ite_false, Nat.add_sub_cancel_left]
  by_cases h : 8 + j < 32
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge a j (by omega)]

/-- The low byte of a 16-bit pair is `b`. -/
theorem low_byte (a b : BitVec 8) : BitVec.ofNat 32 (a ++ b).toNat &&& (0xFF : Word) = b.setWidth 32 := by
  have h : ∀ j < 32, (0xFF : Word).getLsbD j = decide (j < 8) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, h j hj]
  by_cases h8 : j < 8
  · simp [h8]
  · simp [h8, BitVec.getLsbD_of_ge b j (by omega)]

/-- Lane `i` of the columns is the byte in the lane number, bit by bit in the unit's order. -/
theorem crcColumns_at (c : CrcSpec) (v : BitVec 8) {k i s : Nat} (hk : k ≤ 64) (hs : s ≤ 8) (hi : i < 2 ^ k)
    (h : ∀ j < 8, i.testBit (s + j) = v.getLsbD j) :
    (crcColumns c (pack id (2 ^ k)) s).map (fun x => flag x i) = crcBits c v := by
  have hf : ∀ j < 8, flag (pack id (2 ^ k) >>> (s + j)) i = v.getLsbD j := fun j hj => by
    rw [flag, Nat.testBit_shiftRight, Nat.add_comm, testBit_ids hk hi (by omega), h j hj]
  rw [crcColumns, List.map_map, crcBits]
  cases c.right
  · rw [ite_eq_right (by decide), msbBits]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.mp hj
    simpa using hf (7 - j) (by omega)
  · rw [ite_eq_left rfl, lsbBits]
    refine List.map_congr_left fun j hj => ?_
    simpa using hf j (List.mem_range.mp hj)

/-- **The unit on any two bytes.** When the run over all pairs passes, the CRC register holds after
two bytes what `crcStep` alone makes of their bits. -/
theorem crcOnChip_pair {c : CrcSpec} {k : Nat} (hk : 16 ≤ k) (hk' : k ≤ 64) (hF : (crcStart c).sms.size = numSM)
    (hc : ((crcStart c).cfg 0).shift.crcRight = c.right ∧ ((crcStart c).cfg 0).crcPoly = c.poly)
    (h : crcPairs c k = true) (a b : BitVec 8) :
    crcOnChip c [a, b] = (crcBits c a ++ crcBits c b).foldl (crcStep c.right c.poly) c.init := by
  have hi : (a ++ b).toNat < 2 ^ k := Nat.lt_of_lt_of_le (a ++ b).isLt (Nat.pow_le_pow_right (by decide) hk)
  have hA : get 32 (if c.right then shr (ones (2 ^ k)) (pack id (2 ^ k)) 8 else
      shl (ones (2 ^ k)) (shr (ones (2 ^ k)) (pack id (2 ^ k)) 8) 24) (a ++ b).toNat = crcByteWord c a := by
    rw [crcByteWord]
    split
    · rw [get_shr hi _ (by decide), get_ids hk' hi, high_byte]
    · rw [get_shl hi _ (by decide), get_shr hi _ (by decide), get_ids hk' hi, high_byte]
  have hB : get 32 (if c.right then pack id (2 ^ k) &&& rep (ones (2 ^ k)) (0xFF : Word) else
      shl (ones (2 ^ k)) (pack id (2 ^ k) &&& rep (ones (2 ^ k)) (0xFF : Word)) 24) (a ++ b).toNat = crcByteWord c b := by
    rw [crcByteWord]
    split
    · rw [get_and, get_rep (by decide) hi, get_ids hk' hi, low_byte]
    · rw [get_shl hi _ (by decide), get_and, get_rep (by decide) hi, get_ids hk' hi, low_byte]
  rw [crcPairs] at h
  simp only [laneIds_eq, force_eq, Chip.norm_eq] at h
  obtain ⟨ts, R, h1, h2⟩ := runOver_right hi (crcStart c) (fun _ => [(0, 0)])
    ⟨crcStart c, constEnv 0, .feed 0 [crcByteWord c a, crcByteWord c b]⟩ (crcFinal (ones (2 ^ k))
      (feedAll (ones (2 ^ k)) ((crcStart c).cfg 0) (crcColumns c (pack id (2 ^ k)) 8 ++ crcColumns c (pack id (2 ^ k)) 0)
        (rep (ones (2 ^ k)) c.init))) [(40, 0)] 0
    [⟨ones (2 ^ k), Chip.of (ones (2 ^ k)) (crcStart c), .stim, .feed 0
      [if c.right then shr (ones (2 ^ k)) (pack id (2 ^ k)) 8 else
          shl (ones (2 ^ k)) (shr (ones (2 ^ k)) (pack id (2 ^ k)) 8) 24,
        if c.right then pack id (2 ^ k) &&& rep (ones (2 ^ k)) (0xFF : Word) else
          shl (ones (2 ^ k)) (pack id (2 ^ k) &&& rep (ones (2 ^ k)) (0xFF : Word)) 24]⟩] []
  rw [h1] at h
  have hr := h2 (by
      intro t ht _
      obtain rfl := List.mem_singleton.mp ht
      simp only [Thread.at, Chip.at_of hi _ hF, Peer.at, Hosts.at, List.map_cons, List.map_nil, hA, hB]
      rfl) ⟨fun j _ => by simp [extAt], trivial⟩
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hr := hr t ht (by rw [h.1]; exact flag_ones hi)
  have e : crcOnChip c [a, b] = (((World.mk (crcStart c) (constEnv 0)
      (.feed 0 [crcByteWord c a, crcByteWord c b])).run 40).2.st.sm 0).crc := by
    have := runFeed_eq (crcStart c) 0 [crcByteWord c a, crcByteWord c b] (constEnv 0) 40
    show ((runFeed (crcStart c) ((0 : Fin 3) : Nat) [crcByteWord c a, crcByteWord c b] (constEnv 0) 40).2.1.sm 0).crc = _
    rw [this]
  rw [e, show (40 : Nat) = 0 + cycles [(40, 0)] from rfl, hr]
  show get 32 t.chip.m0.crc _ = _
  rw [h.2, get_feedAll hi, List.map_append,
    crcColumns_at c a hk' (by decide) hi (fun j hj => by
      rw [BitVec.testBit_toNat, BitVec.getLsbD_append, ite_eq_right (by omega), Nat.add_sub_cancel_left]),
    crcColumns_at c b hk' (by decide) hi (fun j hj => by
      rw [BitVec.testBit_toNat, BitVec.getLsbD_append, Nat.zero_add, ite_eq_left hj]),
    get_rep (by decide) hi, hc.1, hc.2]

end Pairs

/-- `crcStep` reflected, with the USB polynomial in the low 16 bits, is `crc16Step`. -/
theorem crcStep_usb (bits : List Bool) : ∀ c : BitVec 16,
    bits.foldl (crcStep true 0xA001) (c.setWidth 32) = (bits.foldl crc16Step c).setWidth 32 := by
  induction bits with
  | nil => intro c; rfl
  | cons b bits ih =>
      intro c
      have h : crcStep true 0xA001 (c.setWidth 32) b = (crc16Step c b).setWidth 32 := by
        have h0 : (c.setWidth 32).getLsbD 0 = c.getLsbD 0 := by simp
        have h1 : c.setWidth 32 >>> 1 = (c >>> 1).setWidth 32 := by
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
          by_cases h : 1 + j < 32
          · simp [h]
          · simp [h, BitVec.getLsbD_of_ge c (1 + j) (by omega)]
        rw [crcStep, crc16Step, h0, h1]
        cases c.getLsbD 0 != b
        · simp
        · simp [BitVec.setWidth_xor]
      rw [List.foldl_cons, List.foldl_cons, h, ih]

/-- `crcStep` with the CAN polynomial aligned to bit 31 is `crc15Step`. -/
theorem crcStep_can (bits : List Bool) : ∀ c : BitVec 15,
    bits.foldl (crcStep false (0x4599 <<< 17)) (c.setWidth 32 <<< 17) = (bits.foldl crc15Step c).setWidth 32 <<< 17 := by
  induction bits with
  | nil => intro c; rfl
  | cons b bits ih =>
      intro c
      have h : crcStep false (0x4599 <<< 17) (c.setWidth 32 <<< 17) b = (crc15Step c b).setWidth 32 <<< 17 := by
        have h0 : (c.setWidth 32 <<< 17).getLsbD 31 = c.msb := by simp [BitVec.msb_eq_getLsbD_last]
        have h1 : c.setWidth 32 <<< 17 <<< 1 = (c <<< 1).setWidth 32 <<< 17 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
          omega
        rw [crcStep, crc15Step, h0, h1, show (c.msb != b) = (b != c.msb) by cases c.msb <;> cases b <;> rfl]
        cases b != c.msb
        · simp
        · simp [BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib, canCrcPoly]
      rw [List.foldl_cons, List.foldl_cons, h, ih]

/-- CRC-16/USB on the chip is the host side reference `crc16` over the bits of any two bytes,
least significant bit first. -/
theorem crc_unit_matches_usb : ∀ a b : BitVec 8,
    crc16Usb.result (crcOnChip crc16Usb [a, b]) = (crc16 (bytesBitsLsb [a, b])).setWidth 32 := by
  intro a b
  rw [crcOnChip_pair (c := crc16Usb) (k := 16) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) a b,
    show crc16Usb.init = (0xFFFF : BitVec 16).setWidth 32 from rfl, show crc16Usb.right = true from rfl,
    show crc16Usb.poly = 0xA001 from rfl, crcStep_usb,
    show crcBits crc16Usb a ++ crcBits crc16Usb b = bytesBitsLsb [a, b] by simp [crcBits, crc16Usb, bytesBitsLsb], crc16]
  generalize (bytesBitsLsb [a, b]).foldl crc16Step 0xFFFF = c
  have h : ∀ j < 32, (0xFFFF : Word).getLsbD j = decide (j < 16) ∧
      (BitVec.allOnes 32 >>> 16).getLsbD j = decide (j < 16) := by decide
  show (c.setWidth 32 ^^^ (0xFFFF : Word)) &&& (BitVec.allOnes 32 >>> 16) = _
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, h j hj, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  by_cases h16 : j < 16
  · simp [h16]
  · simp [h16, BitVec.getLsbD_of_ge (~~~c) j (by omega)]

/-- CRC-15/CAN on the chip is the host side reference `crc15` over the bits of any two bytes,
most significant bit first. -/
theorem crc_unit_matches_can : ∀ a b : BitVec 8,
    crc15Can.result (crcOnChip crc15Can [a, b]) = (crc15 (msbBits a ++ msbBits b)).setWidth 32 := by
  intro a b
  rw [crcOnChip_pair (c := crc15Can) (k := 16) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) a b,
    show crc15Can.init = (0 : BitVec 15).setWidth 32 <<< 17 from rfl, show crc15Can.right = false from rfl,
    show crc15Can.poly = 0x4599 <<< 17 from rfl, crcStep_can,
    show crcBits crc15Can a ++ crcBits crc15Can b = msbBits a ++ msbBits b from rfl, crc15]
  generalize (msbBits a ++ msbBits b).foldl crc15Step 0 = c
  have h : ∀ j < 32, (0 : Word).getLsbD j = false ∧ (BitVec.allOnes 32 >>> 17).getLsbD j = decide (j < 15) := by decide
  show ((c.setWidth 32 <<< 17) >>> 17 ^^^ (0 : Word)) &&& (BitVec.allOnes 32 >>> 17) = _
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, h j hj, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  by_cases h15 : j < 15
  · simp [h15, hj, show 17 + j < 32 by omega, show ¬ 17 + j < 17 by omega]
  · simp [h15, BitVec.getLsbD_of_ge c j (by omega)]

end Corollary.Proofs
