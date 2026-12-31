import Wave.Run

/-!
# Specifying timing with a drawing

A `Drawing` is a timing diagram like those in a datasheet. It has one line per pin, cut into cells
of `unit` clocks. A line says what the chip has to do with a pin (drive it, or pull it low and let
go, as on an open-drain bus), or what arrives on a pin from outside. A cell is low, high, driven by
nobody, a bit of the payload, the inverse of one, or free. A free cell of an output demands nothing.
A free cell of an input stands for *every* waveform: the level may change on every clock. A column
with a break mark lasts any number of clocks longer.

`Shows` and `Fits` say what the two kinds of lines mean. `Drawing.check` (`Wave.Check`) evaluates
one run of the chip in `K + 1` lanes, where `K` is the number of payload bits plus the number of
free input clocks. `Drawing.sound` (`Wave.Sound`) is what that proves: for each of the `2 ^ K`
combinations of payload and input waveform, and for all lengths of the breaks, the model of the chip
does what is drawn.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs

/-! ## Drawings and their meaning -/

/-- One cell of a line. -/
inductive Cell where
  | low
  | high
  /-- nobody drives the pin -/
  | float
  /-- anything, and on an input a new level on every clock -/
  | free
  /-- bit `i` of the payload, or its inverse -/
  | bit (i : Nat) (inv : Bool)
  deriving DecidableEq, Repr

/-- Who acts on a line. -/
inductive Side where
  /-- the chip drives it, low and high -/
  | drives
  /-- the chip pulls it low, and lets go for high -/
  | pulls
  /-- it comes from outside -/
  | hears
  deriving DecidableEq, Repr

/-- One line of a drawing. -/
structure Line where
  pin : Nat
  side : Side
  cells : List Cell
  deriving Repr

/-- A timing diagram. A column in `breaks` has a break mark, as in a datasheet: it may last any
number of clocks longer, and the drawing stands for every choice. -/
structure Drawing where
  /-- clocks per cell -/
  unit : Nat
  /-- clocks before the first cell, which look like the first cell -/
  lead : Nat := 0
  /-- cells per line -/
  width : Nat
  /-- the columns with a break mark -/
  breaks : List Nat := []
  lines : List Line
  deriving Repr

namespace Drawing

/-- The clocks of column `c`, when each break lasts `gap` clocks longer. -/
def len (d : Drawing) (gap : Nat → Nat) (c : Nat) : Nat := (if c = 0 then d.lead else 0) + d.unit + if c ∈ d.breaks then gap c else 0

/-- The first clock of column `c`. -/
def start (d : Drawing) (gap : Nat → Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => d.start gap c + d.len gap c

/-- The clocks of the drawing. -/
def clocks (d : Drawing) (gap : Nat → Nat) : Nat := d.start gap d.width

/-- Clock `t` lies in column `c`. -/
def At (d : Drawing) (gap : Nat → Nat) (c t : Nat) : Prop := c < d.width ∧ d.start gap c ≤ t ∧ t < d.start gap (c + 1)

end Drawing

/-- The cell of a line in column `c`. Past the end nothing is demanded. -/
def Line.cell (l : Line) (c : Nat) : Cell := l.cells.getD c .free

/-- What the chip does to a pin (`pinDrive`) in a cell of an output, for the payload `β`. -/
def Cell.Shown (β : Nat → Bool) (s : Side) (x : Cell) (d : Option Bool) : Prop :=
  match x with
  | .free => True
  | .float => d = none
  | .low => d = some false
  | .high => d = if s = .pulls then none else some true
  | .bit i inv => d = if s = .pulls ∧ (β i ^^ inv) = true then none else some (β i ^^ inv)

/-- The levels a cell of an input allows, for the payload `β`. A line that nobody drives is high. -/
def Cell.Allows (β : Nat → Bool) (x : Cell) (v : Bool) : Prop :=
  match x with
  | .free => True
  | .low => v = false
  | .high | .float => v = true
  | .bit i inv => v = (β i ^^ inv)

/-- The outputs `o` are as drawn in column `c`, for the payload `β`. -/
def Drawing.Shown (d : Drawing) (β : Nat → Bool) (c : Nat) (o : ChipOut) : Prop :=
  ∀ l ∈ d.lines, l.side ≠ .hears → (l.cell c).Shown β l.side (pinDrive l.pin o)

/-- The levels `v` from outside are among those drawn in column `c`, for the payload `β`. Pins
without a line from outside are high. -/
def Drawing.Allows (d : Drawing) (β : Nat → Bool) (c : Nat) (v : BitVec 20) : Prop :=
  (∀ l ∈ d.lines, l.side = .hears → (l.cell c).Allows β (v.getLsbD l.pin)) ∧
    ∀ p, p < 20 → (∀ l ∈ d.lines, l.side = .hears → l.pin ≠ p) → v.getLsbD p = true

/-- The outputs `out t` are what is drawn, for the payload `β` and the breaks `gap`. -/
def Drawing.Shows (d : Drawing) (gap : Nat → Nat) (β : Nat → Bool) (out : Nat → ChipOut) : Prop :=
  ∀ c t, d.At gap c t → d.Shown β c (out t)

/-- The levels `lvl t` from outside are among those drawn, for the payload `β` and the breaks
`gap`. -/
def Drawing.Fits (d : Drawing) (gap : Nat → Nat) (β : Nat → Bool) (lvl : Nat → BitVec 20) : Prop :=
  ∀ c t, d.At gap c t → d.Allows β c (lvl t)

/-! ## Levels in lanes -/

/-- A level that depends on the free bits: constant, or bit `i` or its inverse. -/
inductive Level where
  | const (b : Bool)
  | bit (i : Nat) (inv : Bool)
  deriving DecidableEq

/-- The level for the bits `β`. -/
def Level.at (β : Nat → Bool) : Level → Bool
  | .const b => b
  | .bit i inv => β i ^^ inv

/-- The level needs no bit from `k` on. -/
def Level.below (k : Nat) : Level → Bool
  | .const _ => true
  | .bit i _ => decide (i < k)

/-- The level in every lane, as a flag: lane 0 is for "every bit 0", lane `i + 1` for "only bit
`i`". -/
def Level.pack (u : Nat) : Level → Nat
  | .const b => if b then u else 0
  | .bit i inv => 2 ^ (64 * (i + 1)) ^^^ if inv then u else 0

/-- The word whose bit `i` is `f i`, in every lane. -/
def spread (u w : Nat) (f : Nat → Level) : Nat := (List.range w).foldl (fun X i => X ^^^ ((f i).pack u <<< i)) 0

/-- The word whose bit `i` is `f i`, for the bits `β`. -/
def wordOf (β : Nat → Bool) (w : Nat) (f : Nat → Level) : BitVec w :=
  (List.range w).foldl (fun v i => v ^^^ (if (f i).at β then 1#w <<< i else 0)) 0

/-- The lanes whose mix is the run for the bits `β`. -/
def lanes (β : Nat → Bool) : Nat → List Nat
  | 0 => [0]
  | k + 1 => if β k then 0 :: (k + 1) :: lanes β k else lanes β k

/-- An odd set of lanes below `n` is one below any larger number. -/
theorem Odd.mono {n m : Nat} {S : List Nat} (h : Odd n S) (hm : n ≤ m) : Odd m S := by
  induction h with
  | one ha => exact .one (by omega)
  | more ha hb _ ih => exact .more (by omega) (by omega) ih

/-- `lanes β K` is an odd number of lanes, all below `K + 1`. -/
theorem lanes_odd (β : Nat → Bool) : ∀ K, Odd (K + 1) (lanes β K)
  | 0 => .one (by omega)
  | K + 1 => by
      rw [lanes]
      split
      · exact .more (by omega) (by omega) ((lanes_odd β K).mono (by omega))
      · exact (lanes_odd β K).mono (by omega)

/-- The parity over a list is the exclusive or of its first entry and the parity over the others. -/
theorem parity_cons (a : Nat) (S : List Nat) (f : Nat → Bool) : parity (a :: S) f = (f a ^^ parity S f) := rfl

/-- The parity of an exclusive or is the exclusive or of the parities. -/
theorem parity_xor (f g : Nat → Bool) : ∀ S, parity S (fun a => f a ^^ g a) = (parity S f ^^ parity S g)
  | [] => rfl
  | a :: S => by
      rw [parity_cons, parity_cons, parity_cons, parity_xor f g S]
      cases f a <;> cases g a <;> cases parity S f <;> cases parity S g <;> rfl

/-- Lane `i + 1` takes part in the mix if bit `i` is set, and only then. -/
theorem parity_lanes (β : Nat → Bool) {i : Nat} : ∀ {K : Nat}, i < K → parity (lanes β K) (fun a => decide (a = i + 1)) = β i := by
  have big : ∀ K, K ≤ i → parity (lanes β K) (fun a => decide (a = i + 1)) = false := by
    intro K
    induction K with
    | zero => intro _; simp [lanes, parity]
    | succ K ih =>
        intro h
        rw [lanes]
        split
        · rw [parity_cons, parity_cons, ih (by omega)]
          simp [show ¬ K = i by omega]
        · exact ih (by omega)
  intro K
  induction K with
  | zero => intro h; omega
  | succ K ih =>
      intro h
      rw [lanes]
      by_cases hK : i = K
      · subst hK
        split
        · rename_i hb; rw [parity_cons, parity_cons, big _ (Nat.le_refl _), hb]; simp
        · rename_i hb; rw [big _ (Nat.le_refl _)]; simpa using hb
      · split
        · rw [parity_cons, parity_cons, ih (by omega)]
          simp [show ¬ K = i by omega]
        · exact ih (by omega)

/-- The flags of a packed level are its only bits. -/
theorem testBit_pack_level {n : Nat} (x : Level) (a s : Nat) (hs : s < 64) :
    (x.pack (ones n)).testBit (64 * a + s) = (decide (s = 0) && match x with
      | .const b => b && decide (a < n)
      | .bit i inv => decide (a = i + 1) ^^ (inv && decide (a < n))) := by
  cases x with
  | const b =>
      cases b
      · simp [Level.pack]
      · simp only [Level.pack, ite_true, testBit_ones hs, Bool.true_and]; rw [Bool.and_comm]
  | bit i inv =>
      have h2 : (2 ^ (64 * (i + 1))).testBit (64 * a + s) = (decide (s = 0) && decide (a = i + 1)) := by
        rw [Nat.testBit_two_pow]
        by_cases h : s = 0 ∧ a = i + 1
        · obtain ⟨rfl, rfl⟩ := h; simp
        · rw [decide_eq_false (by omega)]
          by_cases h0 : s = 0
          · simp [h0, show ¬ a = i + 1 from fun e => h ⟨h0, e⟩]
          · simp [h0]
      simp only [Level.pack, Nat.testBit_xor, h2]
      cases inv
      · simp
      · simp only [ite_true, testBit_ones hs]
        by_cases h0 : s = 0 <;> simp [h0]

/-- A level in lanes, mixed, is the level for the bits `β`. -/
theorem parity_level (β : Nat → Bool) {K : Nat} {x : Level} (hx : x.below K = true) :
    parity (lanes β K) (fun a => (x.pack (ones (K + 1))).testBit (64 * a)) = x.at β := by
  have h := fun a => testBit_pack_level (n := K + 1) x a 0 (by decide)
  simp only [Nat.add_zero, decide_true, Bool.true_and] at h
  simp only [h]
  cases x with
  | const b => exact parity_const (lanes_odd β K) fun a ha => by simp [Level.at, ha]
  | bit i inv =>
      simp only [parity_xor, Level.at, parity_lanes β (show i < K by simpa [Level.below] using hx)]
      rw [parity_const (lanes_odd β K) (v := inv) fun a ha => by simp [ha]]

/-- Bit `i` of `wordOf β w f` is the level `f i` for the bits `β`. -/
theorem getLsbD_wordOf (β : Nat → Bool) {w : Nat} (f : Nat → Level) {i : Nat} (hi : i < w) : (wordOf β w f).getLsbD i = (f i).at β := by
  have key : ∀ (l : List Nat) (z : BitVec w), l.Nodup →
      (l.foldl (fun v i => v ^^^ (if (f i).at β then 1#w <<< i else 0)) z).getLsbD i =
        (z.getLsbD i ^^ (decide (i ∈ l) && (f i).at β)) := by
    intro l
    induction l with
    | nil => intro z _; simp
    | cons j l ih =>
        intro z hl
        obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
        rw [List.foldl_cons, ih _ h2, BitVec.getLsbD_xor]
        have hj : (if (f j).at β then 1#w <<< j else 0).getLsbD i = (decide (i = j) && (f i).at β) := by
          by_cases h : i = j
          · subst h; cases (f i).at β <;> simp [hi]
          · have : (1#w <<< j).getLsbD i = false := by
              rw [BitVec.getLsbD_shiftLeft]
              by_cases h3 : i < j
              · simp [h3]
              · simp [show i - j ≠ 0 by omega]
            cases (f j).at β <;> simp [h, this]
        rw [hj]
        by_cases h : i = j
        · subst h; simp [h1]
        · simp [h]
  rw [wordOf, key _ _ List.nodup_range]
  simp [hi]

/-- The mix of a spread word is the word. -/
theorem mix_spread (β : Nat → Bool) {K w : Nat} (hw : w ≤ 64) {f : Nat → Level} (hf : ∀ i, i < w → (f i).below K = true) :
    mix w (lanes β K) (spread (ones (K + 1)) w f) = wordOf β w f := by
  have key : ∀ (l : List Nat) (z : Nat) (v : BitVec w), (∀ i ∈ l, i < w) → mix w (lanes β K) z = v →
      mix w (lanes β K) (l.foldl (fun X i => X ^^^ ((f i).pack (ones (K + 1)) <<< i)) z) =
        l.foldl (fun v i => v ^^^ (if (f i).at β then 1#w <<< i else 0)) v := by
    intro l
    induction l with
    | nil => intro z v _ h; exact h
    | cons j l ih =>
        intro z v hl h
        have hj := hl j List.mem_cons_self
        refine ih _ _ (fun i hi => hl i (List.mem_cons_of_mem _ hi)) ?_
        rw [mix_xor, h]
        congr 1
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb : ∀ a, ((f j).pack (ones (K + 1)) <<< j).testBit (64 * a + i) =
            (decide (i = j) && ((f j).pack (ones (K + 1))).testBit (64 * a)) := by
          intro a
          rw [Nat.testBit_shiftLeft]
          by_cases hij : i = j
          · subst hij; simp
          · by_cases hlt : j < i
            · rw [show 64 * a + i - j = 64 * a + (i - j) by omega, testBit_pack_level _ _ _ (by omega)]
              simp [hij, show ¬ i - j = 0 by omega]
            · by_cases ha : a = 0
              · subst ha; simp [hij, show ¬ j ≤ i by omega]
              · rw [show 64 * a + i - j = 64 * (a - 1) + (64 + i - j) by omega, testBit_pack_level _ _ _ (by omega)]
                simp [hij, show ¬ 64 + i - j = 0 by omega]
        rw [getLsbD_mix]
        simp only [hb]
        by_cases hij : i = j
        · subst hij
          simp only [decide_true, Bool.true_and, hi]
          rw [parity_level β (hf i hj)]
          cases (f i).at β <;> simp [hi]
        · have h0 : ∀ S : List Nat, parity S (fun _ => false) = false := fun S => by
            induction S with
            | nil => rfl
            | cons a S ih => rw [parity_cons, ih]; rfl
          simp only [hij, decide_false, Bool.false_and, h0, Bool.and_false]
          have : (1#w <<< j).getLsbD i = false := by
            rw [BitVec.getLsbD_shiftLeft]
            by_cases h3 : i < j
            · simp [h3]
            · simp [show i - j ≠ 0 by omega]
          cases (f j).at β <;> simp [this]
  exact key _ _ _ (fun i hi => List.mem_range.mp hi) (mix_zero w _)

/-! ## The number 1 in every lane, in closed form -/

/-- The number `ones n`, computed without recursion. -/
def everyLane (n : Nat) : Nat := (2 ^ (64 * n) - 1) / (2 ^ 64 - 1)

/-- `everyLane n` is the number `ones n`. -/
theorem everyLane_eq (n : Nat) : everyLane n = ones n := by
  have h : ∀ n, ones n * (2 ^ 64 - 1) = 2 ^ (64 * n) - 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have e : ones (n + 1) = 2 ^ (64 * n) * 1 + ones n := rfl
        have hp : 0 < 2 ^ (64 * n) := Nat.two_pow_pos _
        rw [e, Nat.add_mul, ih, show 64 * (n + 1) = 64 * n + 64 by omega, Nat.pow_add, Nat.mul_one, Nat.mul_sub, Nat.mul_one]
        have : 2 ^ (64 * n) ≤ 2 ^ (64 * n) * 2 ^ 64 := Nat.le_mul_of_pos_right _ (by decide)
        omega
  rw [everyLane, ← h, Nat.mul_div_cancel _ (by decide)]

end Wave
