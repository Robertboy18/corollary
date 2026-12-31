import Corollary.ISA

/-!
# Packing simulations into one number

One byte gives us 256 runs to check. Some proofs need 65,536. We pack each copy of the chip into a 64-bit lane of a single natural number. Lean’s kernel
uses GMP for big integers, so a single operation can update all the lanes at once.

This file has the arithmetic for that. `n` words are packed into one number, word `a` at bit `64 a`.
A bitwise operation on the packed number is that operation in every lane, so the kernel does `n`
word operations in one step. Data words have 32 bits. The 32 bits above them are zero and keep a
carry from running into the next lane.

`get w X a` is the `w`-bit word in lane `a` of `X`, and `flag X a` its lowest bit. The lemmas say
what each packed operation does to `get` and `flag`, for every number of lanes. They hold for every
natural number, whether somebody packed it or not, so there's no condition to carry around.
-/

namespace Corollary.Lanes

/-- The values `f 0, …, f (n - 1)` packed, with `f a` in lane `a`. -/
def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ (64 * n) * f n + pack f n

/-- The number 1 in each of `n` lanes. Most operations need it, to know which lanes there are. -/
def ones (n : Nat) : Nat := pack (fun _ => 1) n

/-- The low `w` bits of lane `a`. -/
def get (w X a : Nat) : BitVec w := BitVec.ofNat w (X >>> (64 * a))

/-- The lowest bit of lane `a`. -/
def flag (X a : Nat) : Bool := X.testBit (64 * a)

/-- Bit `i` of the word in lane `a` is bit `64 a + i` of the number. -/
theorem getLsbD_get (w X a i : Nat) :
    (get w X a).getLsbD i = (decide (i < w) && X.testBit (64 * a + i)) := by
  simp [get, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]

/-- Bit `i` of the word in lane `a`, written with an index, is bit `64 a + i` of the number. -/
@[simp] theorem getElem_get (w X a i : Nat) (hi : i < w) : (get w X a)[i] = X.testBit (64 * a + i) := by
  rw [← BitVec.getLsbD_eq_getElem hi, getLsbD_get]; simp [hi]

/-- Packed values take up `64 n` bits and no more. -/
theorem pack_lt {f : Nat → Nat} : ∀ {n : Nat}, (∀ a < n, f a < 2 ^ 64) → pack f n < 2 ^ (64 * n)
  | 0, _ => by simp [pack]
  | n + 1, h => by
      have ih := pack_lt (n := n) fun a ha => h a (by omega)
      have hn := h n (by omega)
      have : 2 ^ (64 * n) * f n + 2 ^ (64 * n) ≤ 2 ^ (64 * n) * 2 ^ 64 := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hn
      have h2 : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by
        rw [← Nat.pow_add]; congr 1
      rw [pack, h2]; omega

/-- Each value is found again in its lane, bit by bit. -/
theorem testBit_pack {f : Nat → Nat} : ∀ {n : Nat}, (∀ a < n, f a < 2 ^ 64) → ∀ {a i : Nat},
    i < 64 → (pack f n).testBit (64 * a + i) = (decide (a < n) && (f a).testBit i)
  | 0, _, _, _, _ => by simp [pack]
  | n + 1, h, a, i, hi => by
      have ih := testBit_pack (n := n) (fun a ha => h a (by omega)) (a := a) hi
      have hlt := pack_lt (n := n) fun a ha => h a (by omega)
      rw [pack, Nat.testBit_two_pow_mul_add _ hlt]
      by_cases h1 : a < n
      · rw [ite_eq_left (by omega), ih]
        simp [h1, show a < n + 1 by omega]
      · rw [ite_eq_right (by omega)]
        by_cases h2 : a = n
        · subst h2
          simp
        · have : (f n).testBit (64 * a + i - 64 * n) = false := by
            apply Nat.testBit_lt_two_pow
            exact Nat.lt_of_lt_of_le (h n (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
          simp [this, show ¬ a < n + 1 by omega]

/-- Multiplying the packed number by a constant multiplies every lane. -/
theorem mul_pack (v : Nat) (f : Nat → Nat) : ∀ n, v * pack f n = pack (fun a => v * f a) n
  | 0 => by simp [pack]
  | n + 1 => by rw [pack, pack, Nat.mul_add, mul_pack v f n]; simp only [Nat.mul_left_comm]

/-- Adding packed numbers adds lane by lane. -/
theorem pack_add (f g : Nat → Nat) : ∀ n, pack f n + pack g n = pack (fun a => f a + g a) n
  | 0 => by simp [pack]
  | n + 1 => by simp only [pack, ← pack_add f g n, Nat.mul_add]; omega

/-- A constant times `ones` has the constant in every lane. -/
theorem testBit_mul_ones {v : Nat} (hv : v < 2 ^ 64) {n a i : Nat} (hi : i < 64) :
    (v * ones n).testBit (64 * a + i) = (decide (a < n) && v.testBit i) := by
  rw [ones, mul_pack, testBit_pack (fun _ _ => by simpa using hv) hi, Nat.mul_one]

/-- `ones` has the lowest bit of every lane and nothing else. -/
theorem testBit_ones {n a i : Nat} (hi : i < 64) :
    (ones n).testBit (64 * a + i) = (decide (a < n) && decide (i = 0)) := by
  have := testBit_mul_ones (v := 1) (by decide) (n := n) (a := a) hi
  rw [Nat.one_mul] at this
  rw [this]
  congr 1
  cases i <;> simp [Nat.testBit_succ]

/-- Every bit of a number is some bit of some lane. -/
theorem lane_index (j : Nat) : 64 * (j / 64) + j % 64 = j := Nat.div_add_mod j 64

/-- Two numbers are equal if all bits of all lanes are. -/
theorem ext_lanes {X Y : Nat} (h : ∀ a i, i < 64 → X.testBit (64 * a + i) = Y.testBit (64 * a + i)) :
    X = Y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [← lane_index j]
  exact h _ _ (Nat.mod_lt _ (by decide))

/-- Masking with `m` in every lane gives the masked lanes, packed. -/
theorem and_mul_ones (X : Nat) {m : Nat} (hm : m < 2 ^ 64) (n : Nat) :
    X &&& (m * ones n) = pack (fun a => (X >>> (64 * a)) &&& m) n := by
  apply ext_lanes
  intro a i hi
  rw [Nat.testBit_and, testBit_mul_ones hm hi,
    testBit_pack (fun a _ => Nat.lt_of_le_of_lt Nat.and_le_right hm) hi]
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  cases X.testBit (64 * a + i) <;> cases decide (a < n) <;> simp

/-! ## Word operations -/

section Ops

variable {n a : Nat}

/-- In each lane, and is and. -/
@[simp] theorem get_and (w X Y a : Nat) : get w (X &&& Y) a = get w X a &&& get w Y a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- In each lane, or is or. -/
@[simp] theorem get_or (w X Y a : Nat) : get w (X ||| Y) a = get w X a ||| get w Y a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- In each lane, xor is xor. -/
@[simp] theorem get_xor (w X Y a : Nat) : get w (X ^^^ Y) a = get w X a ^^^ get w Y a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- Zero has zero in every lane. -/
@[simp] theorem get_zero (w a : Nat) : get w 0 a = 0 := by
  simp [get]

/-- Zero has no flag set. -/
@[simp] theorem flag_zero (a : Nat) : flag 0 a = false := by
  simp [flag]

/-- The word `v` in every lane. `u` is the number with a one in each lane (`ones n`). -/
def rep (u : Nat) {w : Nat} (v : BitVec w) : Nat := v.toNat * u

/-- Every lane of `rep (ones n) v` holds `v`. -/
theorem get_rep {w : Nat} (hw : w ≤ 64) (ha : a < n) (v : BitVec w) :
    get w (rep (ones n) v) a = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hv : v.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hw)
  rw [getLsbD_get, rep, testBit_mul_ones hv (by omega)]
  simp [hi, ha, BitVec.getLsbD]

/-- The word `v` in the lanes whose flag is set in `L`, and 0 in the others. -/
def fill (u L : Nat) (v : Nat) : Nat := v * (L &&& u)

/-- Keeping the lowest bit of every lane leaves just the flags. -/
theorem and_ones (L n : Nat) : L &&& ones n = pack (fun a => (flag L a).toNat) n := by
  have := and_mul_ones L (m := 1) (by decide) n
  rw [Nat.one_mul] at this
  rw [this]
  congr 1
  funext a
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => cases h : L.testBit (64 * a) <;> simp [flag, h]
  | succ i => cases h : L.testBit (64 * a) <;> simp [flag, h, Nat.testBit_succ]

/-- Bit by bit, `fill` is `v` where the flag is set. -/
theorem testBit_fill {v : Nat} (hv : v < 2 ^ 64) (L : Nat) {i : Nat} (hi : i < 64) :
    (fill (ones n) L v).testBit (64 * a + i) = (decide (a < n) && (flag L a && v.testBit i)) := by
  rw [fill, and_ones, mul_pack, testBit_pack _ hi]
  · cases flag L a <;> simp
  · intro a _
    cases flag L a <;> simp [hv]

/-- In a lane, `fill` is `v` or 0. -/
theorem get_fill {w v : Nat} (hw : w ≤ 64) (hv : v < 2 ^ 64) (ha : a < n) (L : Nat) :
    get w (fill (ones n) L v) a = if flag L a then BitVec.ofNat w v else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_get, testBit_fill hv L (by omega)]
  cases flag L a
  · simp
  · simp only [ite_true, BitVec.getLsbD_ofNat]
    simp [hi, ha]

/-- In a lane, the flag of an exclusive or is the exclusive or of the flags. -/
@[simp] theorem flag_xor (X Y a : Nat) : flag (X ^^^ Y) a = (flag X a != flag Y a) := by
  simp [flag]

/-- In a lane, the flag of an `and` is set if both flags are. -/
@[simp] theorem flag_and (X Y a : Nat) : flag (X &&& Y) a = (flag X a && flag Y a) := by
  simp [flag]

/-- In a lane, the flag of an `or` is set if one of the flags is. -/
@[simp] theorem flag_or (X Y a : Nat) : flag (X ||| Y) a = (flag X a || flag Y a) := by
  simp [flag]

/-- `ones` has the flag of every lane set. -/
theorem flag_ones (ha : a < n) : flag (ones n) a = true := by
  have := testBit_ones (n := n) (a := a) (i := 0) (by decide)
  simpa [flag, ha] using this

/-- The flag of a lane is bit 0 of the word in it. -/
theorem flag_eq_get {w : Nat} (hw : 0 < w) (X a : Nat) : flag X a = (get w X a).getLsbD 0 := by
  simp [flag, hw]

/-- Shift the number right by `i`, and the flags are bit `i` of every word. -/
theorem flag_shiftRight {w i : Nat} (hi : i < w) (X a : Nat) :
    flag (X >>> i) a = (get w X a).getLsbD i := by
  simp [flag, hi, Nat.testBit_shiftRight, Nat.add_comm]

/-- Shift the 32-bit word in every lane to the right. -/
def shr (u X k : Nat) : Nat := (X >>> k) &&& ((2 ^ (32 - k) - 1) * u)

/-- In a lane, `shr` is a right shift. -/
theorem get_shr (ha : a < n) (X : Nat) {k : Nat} (hk : k ≤ 32) :
    get 32 (shr (ones n) X k) a = get 32 X a >>> k := by
  have hm : 2 ^ (32 - k) - 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
      (Nat.pow_le_pow_right (by omega) (by omega))
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_get, shr, Nat.testBit_and, testBit_mul_ones hm (by omega), Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_ushiftRight, getLsbD_get]
  have h1 : k + (64 * a + i) = 64 * a + (k + i) := by omega
  have h2 : decide (i < 32 - k) = decide (k + i < 32) := by congr 1; exact propext (by omega)
  rw [h1, h2]
  simp [hi, ha, Bool.and_comm]

/-- Shift the 32-bit word in every lane to the left. -/
def shl (u X k : Nat) : Nat := (X <<< k) &&& ((2 ^ k * (2 ^ (32 - k) - 1)) * u)

/-- In a lane, `shl` is a left shift. -/
theorem get_shl (ha : a < n) (X : Nat) {k : Nat} (hk : k ≤ 32) :
    get 32 (shl (ones n) X k) a = get 32 X a <<< k := by
  have hm : 2 ^ k * (2 ^ (32 - k) - 1) < 2 ^ 64 := by
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_get, shl, Nat.testBit_and, testBit_mul_ones hm (by omega), Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_shiftLeft, getLsbD_get]
  by_cases hik : i < k
  · simp [hik, show ¬ k ≤ i by omega]
  · have h1 : 64 * a + i - k = 64 * a + (i - k) := by omega
    rw [h1]
    simp [hi, ha, hik, show k ≤ i by omega, show k ≤ 64 * a + i by omega,
      show i - k < 32 - k by omega, show i - k < 32 by omega]

/-- Rotate the 32-bit word in every lane to the left. -/
def rotl (u X k : Nat) : Nat := shl u X k ||| shr u X (32 - k)

/-- In a lane, `rotl` is a rotation to the left. -/
theorem get_rotl (ha : a < n) (X : Nat) {k : Nat} (hk : k < 32) :
    get 32 (rotl (ones n) X k) a = (get 32 X a).rotateLeft k := by
  rw [rotl, get_or, get_shl ha X (by omega), get_shr ha X (by omega), BitVec.rotateLeft_def,
    Nat.mod_eq_of_lt hk]

/-- Rotate the 32-bit word in every lane to the right. -/
def rotr (u X k : Nat) : Nat := shr u X k ||| shl u X (32 - k)

/-- In a lane, `rotr` is a rotation to the right. -/
theorem get_rotr (ha : a < n) (X : Nat) {k : Nat} (hk : k < 32) :
    get 32 (rotr (ones n) X k) a = (get 32 X a).rotateRight k := by
  rw [rotr, get_or, get_shr ha X (by omega), get_shl ha X (by omega), BitVec.rotateRight_def,
    Nat.mod_eq_of_lt hk]

/-- Add `2^32 - 1` in every lane. The carry lands in bit 32, which says that the word wasn't zero. -/
def bump (u X : Nat) : Nat := (X &&& ((2 ^ 32 - 1) * u)) + (2 ^ 32 - 1) * u

/-- In every lane, `bump` adds `2 ^ 32 - 1` to the word, and no lane runs into the next one. -/
theorem bump_eq (n X : Nat) :
    bump (ones n) X = pack (fun a => (get 32 X a).toNat + (2 ^ 32 - 1)) n := by
  rw [bump, and_mul_ones X (by decide) n, ones, mul_pack, pack_add]
  congr 1
  funext a
  rw [Nat.and_two_pow_sub_one_eq_mod, get, BitVec.toNat_ofNat, Nat.mul_one]

/-- The lanes whose 32-bit word isn't zero, as flags. -/
def nz (u X : Nat) : Nat := bump u X >>> 32 &&& u

/-- A lane's flag in `nz` says that its word isn't zero. -/
theorem flag_nz (ha : a < n) (X : Nat) : flag (nz (ones n) X) a = (get 32 X a != 0) := by
  have hb : ∀ a < n, (get 32 X a).toNat + (2 ^ 32 - 1) < 2 ^ 64 := fun a _ => by
    have := (get 32 X a).isLt; omega
  rw [nz, flag_and, flag_ones ha, Bool.and_true, flag, Nat.testBit_shiftRight, Nat.add_comm,
    bump_eq, testBit_pack hb (by decide)]
  have hv := (get 32 X a).isLt
  have hne : (get 32 X a != 0) = decide ((get 32 X a).toNat ≠ 0) := by
    by_cases h : get 32 X a = 0
    · simp [h]
    · have h' : (get 32 X a).toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
      simp [h']
      exact h
  rw [hne]
  generalize (get 32 X a).toNat = v at hv ⊢
  simp only [ha, decide_true, Bool.true_and]
  by_cases h0 : v = 0
  · subst h0; simp; decide
  · have : v + (2 ^ 32 - 1) = 2 ^ 32 * 1 + (v - 1) := by omega
    rw [this, Nat.testBit_two_pow_mul_add _ (by omega)]
    simp [h0]

/-- Subtract one from the 32-bit word in every lane, wrapping around at zero. -/
def dec (u X : Nat) : Nat := bump u X &&& ((2 ^ 32 - 1) * u)

/-- In a lane, `dec` takes one off the word, and 0 becomes the largest word. -/
theorem get_dec (ha : a < n) (X : Nat) : get 32 (dec (ones n) X) a = get 32 X a - 1 := by
  have hb : ∀ a < n, (get 32 X a).toNat + (2 ^ 32 - 1) < 2 ^ 64 := fun a _ => by
    have := (get 32 X a).isLt; omega
  have : get 32 (dec (ones n) X) a = BitVec.ofNat 32 ((get 32 X a).toNat + (2 ^ 32 - 1)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_get, dec, Nat.testBit_and, testBit_mul_ones (by decide) (by omega), bump_eq,
      testBit_pack hb (by omega), BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi, ha]
  rw [this]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub]
  congr 1
  rw [Nat.add_comm]
  rfl

/-- Bit `i` of many numbers or-ed together is set if one of them has it. -/
theorem testBit_foldl_or {α : Type} (g : α → Nat) (i : Nat) : ∀ (l : List α) (z : Nat),
    (l.foldl (fun acc x => acc ||| g x) z).testBit i = (z.testBit i || l.any fun x => (g x).testBit i)
  | [], z => by simp
  | x :: l, z => by
      rw [List.foldl_cons, testBit_foldl_or g i l, Nat.testBit_or, List.any_cons, Bool.or_assoc]

/-- Reverse the bits of the 32-bit word in every lane. -/
def rev (u X : Nat) : Nat :=
  (List.range 32).foldl (fun acc i => acc ||| (((X >>> i) &&& u) <<< (31 - i))) 0

/-- In a lane, `rev` gives the word with its bits reversed. -/
theorem get_rev (ha : a < n) (X : Nat) : get 32 (rev (ones n) X) a = (get 32 X a).reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_get, rev, testBit_foldl_or, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD,
    getLsbD_get]
  have key : ∀ i, i < 32 → ((((X >>> i) &&& ones n) <<< (31 - i)).testBit (64 * a + j)) =
      (decide (i = 31 - j) && X.testBit (64 * a + i)) := by
    intro i hi
    rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h : i = 31 - j
    · subst h
      have h1 : 64 * a + j - (31 - (31 - j)) = 64 * a + 0 := by omega
      have h2 : 31 - j + (64 * a + 0) = 64 * a + (31 - j) := by omega
      have h3 : 64 * a + j ≥ 31 - (31 - j) := by omega
      rw [h1, testBit_ones (by decide), h2]
      simp only [h3, ha]
      simp
    · by_cases hle : 31 - i ≤ 64 * a + j
      · have h2 : (ones n).testBit (64 * a + j - (31 - i)) = false := by
          rw [← lane_index (64 * a + j - (31 - i)), testBit_ones (Nat.mod_lt _ (by decide))]
          have : (64 * a + j - (31 - i)) % 64 ≠ 0 := by omega
          simp [this]
        simp [h2, h]
      · simp [h, hle]
  have hany : ((List.range 32).any fun i => ((((X >>> i) &&& ones n) <<< (31 - i)).testBit (64 * a + j))) =
      X.testBit (64 * a + (31 - j)) := by
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨i, hi, h⟩
      rw [key i (List.mem_range.1 hi)] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [← h.1]; exact h.2
    · intro h
      exact ⟨31 - j, List.mem_range.2 (by omega), by rw [key _ (by omega)]; simp [h]⟩
  rw [hany]
  simp [hj, show 31 - j < 32 by omega]

/-! ## Choosing between two numbers lane by lane -/

/-- All 64 bits of each lane whose flag is set in `T`, as a mask. -/
def lanesOf (u T : Nat) : Nat := fill u T (2 ^ 64 - 1)

/-- `X` in the lanes of the mask `A` and `Y` in the lanes of the mask `B`. -/
def pick (A B X Y : Nat) : Nat := if X = Y then X else (X &&& A) ||| (Y &&& B)

/-- In a lane, `pick` is the word of `X` or the word of `Y`, as the flag in `T` says. -/
theorem get_pick (ha : a < n) (T : Nat) {w : Nat} (hw : w ≤ 64) (X Y : Nat) :
    get w (pick (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)) X Y) a =
      if flag T a then get w X a else get w Y a := by
  unfold pick
  split
  · rename_i h; subst h; simp
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : i < 64 := by omega
    rw [getLsbD_get, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, lanesOf, lanesOf,
      testBit_fill (by decide) _ h1, testBit_fill (by decide) _ h1, Nat.testBit_two_pow_sub_one,
      flag_xor, flag_ones ha]
    cases flag T a <;> simp [ha, hi, h1]

/-- In a lane, the flag of `pick` is the flag of `X` or the flag of `Y`, as the flag in `T` says. -/
theorem flag_pick (ha : a < n) (T : Nat) (X Y : Nat) :
    flag (pick (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)) X Y) a =
      if flag T a then flag X a else flag Y a := by
  rw [flag_eq_get (w := 1) (by decide), get_pick ha T (by decide), flag_eq_get (w := 1) (by decide) X,
    flag_eq_get (w := 1) (by decide) Y]
  cases flag T a <;> rfl

/-- For two lists of packed words, `pick` gives a lane its words of `l` or its words of `m`, as the
flag in `T` says. `f` is what is done with each word after that. -/
theorem map_pick {β : Type _} {w : Nat} (hw : w ≤ 64) (ha : a < n) (T : Nat) (f : BitVec w → β) :
    ∀ l m : List Nat, l.length = m.length →
      (List.zipWith (pick (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n))) l m).map (fun X => f (get w X a)) =
        if flag T a then l.map (fun X => f (get w X a)) else m.map (fun X => f (get w X a))
  | [], [], _ => by simp
  | x :: l, y :: m, h => by
      have ih := map_pick hw ha T f l m (by simpa using h)
      rw [List.zipWith_cons_cons, List.map_cons, ih, get_pick ha T hw]
      cases flag T a <;> simp

/-- For two lists of packed words, `pick` gives a lane its words of `l` or its words of `m`, as the
flag in `T` says. -/
theorem map_get_pick {w : Nat} (hw : w ≤ 64) (ha : a < n) (T : Nat) (l m : List Nat) (h : l.length = m.length) :
    (List.zipWith (pick (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n))) l m).map (get w · a) =
      if flag T a then l.map (get w · a) else m.map (get w · a) :=
  map_pick hw ha T (fun v => v) l m h

end Ops

end Corollary.Lanes
