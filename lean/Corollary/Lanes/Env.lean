import Corollary.Lanes.Target

/-!
# Pin inputs per lane

`Peer` is what the chip is talking to: a fixed stimulus, a wire from one pin to another, an I2C
target, an SWD target or a CAN node. These are the environments of `Corollary.Scenario`, with their
data packed. `Peer.step` works out the levels at the pads for one cycle from what the chip puts out,
and `Peer.step_at` says that in every lane they are the ones of `Env.pads`.
-/

namespace Corollary.Lanes

open Corollary.Proofs

/-! ## Outputs and pads -/

/-- What the chip puts out in every lane. Bits 0 to 14 are the levels of the pins, and bits 15 to 22
say which of pins 0 to 7 are driven. -/
def Chip.outs (u : Nat) (F : ChipState) (c : Chip) : Nat :=
  ((c.sh.out ^^^ rep u F.gpio.outInv) &&& rep u (0x7FFF : Word)) |||
    (((c.sh.dir ^^^ rep u F.gpio.oeInv) &&& rep u (0xFF : Word)) <<< 15)

/-- `w` bits of lane `a`, from bit `i` on. -/
def field (w X a i : Nat) : BitVec w := BitVec.ofNat w (X >>> (64 * a + i))

/-- Bit `j` of a field that starts at bit `i` is bit `i + j` of the lane. -/
theorem getLsbD_field (w X a i j : Nat) :
    (field w X a i).getLsbD j = (decide (j < w) && X.testBit (64 * a + (i + j))) := by
  simp [field, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.add_assoc]

/-- What lane `a` puts out, from `Chip.outs`. -/
def outAt (X a : Nat) : ChipOut :=
  { uioOut := field 8 X a 0, uioOe := field 8 X a 15, uoOut := field 7 X a 8 }

section Correct

variable {n a : Nat}

/-- A bit of a lane is that bit of its word. -/
theorem testBit_get {w X a i : Nat} (hi : i < w) : X.testBit (64 * a + i) = (get w X a).getLsbD i := by
  simp [hi]

/-- `Chip.outs` bit by bit. In a lane, bits 0 to 14 are the levels of GPIO 0 to 14 and bits 15 to 22
the output enables of `uio`, both after the inverters. -/
theorem testBit_outs (ha : a < n) (F : ChipState) (c : Chip) {i : Nat} (hi : i < 23) :
    (c.outs (ones n) F).testBit (64 * a + i) =
      if i < 15 then ((get 32 c.sh.out a).getLsbD i ^^ F.gpio.outInv.getLsbD i)
      else ((get 32 c.sh.dir a).getLsbD (i - 15) ^^ F.gpio.oeInv.getLsbD (i - 15)) := by
  have h1 : ∀ i, i < 23 → (0x7FFF : Word).getLsbD i = decide (i < 15) := by decide
  have h2 : ∀ i, i < 8 → (0xFF : Word).getLsbD i = true := by decide
  rw [Chip.outs, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
    testBit_rep (by decide) (by omega) ha, testBit_rep (by decide) (by omega) ha, h1 i hi]
  by_cases h : i < 15
  · by_cases h0 : 15 ≤ 64 * a + i
    · -- the low bits of the enables come from the lane below, where they are masked
      have : ((c.sh.dir ^^^ rep (ones n) F.gpio.oeInv) &&& rep (ones n) (0xFF : Word)).testBit
          (64 * a + i - 15) = false := by
        have ha' : 1 ≤ a := by omega
        have e : 64 * a + i - 15 = 64 * (a - 1) + (49 + i) := by omega
        have h3 : ∀ i, i < 15 → (0xFF : Word).getLsbD (49 + i) = false := by decide
        rw [e, Nat.testBit_and, testBit_rep (by decide) (by omega) (by omega : a - 1 < n), h3 i h,
          Bool.and_false]
      rw [this, Bool.and_false, Bool.or_false]
      simp [h, testBit_get (by omega : i < 32)]
    · simp [h, h0, testBit_get (by omega : i < 32)]
  · have e : 64 * a + i - 15 = 64 * a + (i - 15) := by omega
    rw [e, Nat.testBit_and, Nat.testBit_xor, testBit_rep (by decide) (by omega) ha,
      testBit_rep (by decide) (by omega) ha, h2 (i - 15) (by omega)]
    simp [h, show 15 ≤ 64 * a + i by omega, testBit_get (by omega : i - 15 < 32)]

/-- In a lane, `Chip.outs` is what that lane's chip puts out. -/
theorem Chip.outs_at (ha : a < n) (F : ChipState) (c : Chip) :
    outAt (c.outs (ones n) F) a = (c.at F a).outputs := by
  simp only [outAt, ChipState.outputs, Chip.at, Pins.at, ChipOut.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [getLsbD_field, testBit_outs ha F c (by omega)]
    simp [hi, show i < 15 by omega]
  · rw [getLsbD_field, testBit_outs ha F c (by omega)]
    simp [hi, show ¬ 15 + i < 15 by omega]
  · rw [getLsbD_field, testBit_outs ha F c (by omega)]
    simp [hi, show 8 + i < 15 by omega]

end Correct

/-- The levels that the pins would have if nothing outside drove them, in every lane
(`drivenLevel`), from `Chip.outs`. Above pin 14 they are high. -/
def levels (u X : Nat) : Nat :=
  (X &&& rep u (0x7FFF : Word)) ||| (((X >>> 15) &&& rep u (0xFF : Word)) ^^^ rep u (0xFF : Word)) |||
    rep u (0xFFFFFFFFFFFF8000 : BitVec 64)

/-- In a lane, `levels` are the levels of that lane's chip. -/
theorem testBit_levels {n a : Nat} (ha : a < n) (X : Nat) {i : Nat} (hi : i < 64) :
    (levels (ones n) X).testBit (64 * a + i) = drivenLevel (outAt X a) i := by
  have h1 : ∀ i, i < 64 → (0x7FFF : Word).getLsbD i = decide (i < 15) := by decide
  have h2 : ∀ i, i < 64 → (0xFF : Word).getLsbD i = decide (i < 8) := by decide
  have h3 : ∀ i, i < 64 → (0xFFFFFFFFFFFF8000 : BitVec 64).getLsbD i = decide (15 ≤ i) := by decide
  have e1 : 15 + (64 * a + i) = 64 * a + (15 + i) := by omega
  simp only [levels, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    testBit_rep (by decide : 32 ≤ 64) hi ha, testBit_rep (by decide : 64 ≤ 64) hi ha,
    h1 i hi, h2 i hi, h3 i hi, drivenLevel, outAt, getLsbD_field, e1]
  by_cases h8 : i < 8
  · simp [h8, show i < 15 by omega, show ¬ 15 ≤ i by omega]
    cases X.testBit (64 * a + i) <;> cases X.testBit (64 * a + (15 + i)) <;> rfl
  · by_cases h15 : i < 15
    · simp [h8, h15, show ¬ 15 ≤ i by omega, show i - 8 < 7 by omega, show 8 + (i - 8) = i by omega]
    · simp [h8, h15, show 15 ≤ i by omega]

/-! ## Environments -/

/-- What is attached to the pads, in every lane. -/
inductive Peer where
  /-- Levels from outside, given for every cycle by the run. -/
  | stim
  /-- `Env.loopback` -/
  | loop (pairs : List (Nat × Nat))
  /-- `Env.loopbackPulled` -/
  | pulled (pairs : List (Nat × Nat)) (low : List Nat)
  /-- `Env.i2cSlave` -/
  | slave (m : Slave)
  /-- `Env.swdTarget` -/
  | target (m : Target)
  /-- `Env.canNode`, in the same state in every lane. -/
  | can (m : CanNode)

/-- The environment in lane `a`. `sched a` is the stimulus of lane `a`. -/
def Peer.at (sched : Nat → List (Nat × BitVec 20)) (a : Nat) : Peer → Env
  | .stim => .stimulus (sched a)
  | .loop pairs => .loopback pairs
  | .pulled pairs low => .loopbackPulled pairs low
  | .slave m => .i2cSlave (m.at a)
  | .target m => .swdTarget (m.at a)
  | .can m => .canNode m

/-- The level that a schedule gives the pads in a cycle. -/
def extAt (sched : List (Nat × BitVec 20)) (cycle : Nat) : BitVec 20 :=
  (sched.filter fun (c, _) => c ≤ cycle).foldl (fun _ (_, v) => v) (BitVec.allOnes 20)

/-- Bit `s` of every lane, as a flag. It's set if `s` isn't a bit of a lane. -/
def levelBit (u L s : Nat) : Nat := if s < 64 then (L >>> s) &&& u else u

/-- `L` with bit `d` replaced by bit `s` of `L` for every pair `(s, d)`. If two pairs have the same
`d`, the first one counts. -/
def wire (u L : Nat) : List (Nat × Nat) → Nat
  | [] => L
  | (s, d) :: rest =>
      if d < 20 then
        (wire u L rest &&& rep u (~~~((1 : BitVec 64) <<< d))) ||| (levelBit u L s <<< d)
      else wire u L rest

/-- The pins below 8 in `low`, as a mask. -/
def lowMask (low : List Nat) : BitVec 64 :=
  low.foldl (fun acc s => if s < 8 then acc ||| ((1 : BitVec 64) <<< s) else acc) 0

/-- The pads under a stimulus with the levels `E` from outside, from `Chip.outs`. -/
def stimPads (u E X : Nat) : Nat :=
  let oe := (X >>> 15) &&& rep u (0xFF : Word)
  (X &&& (oe ||| rep u (0x7F00 : Word))) ||| (E &&& ((oe ^^^ rep u (0xFF : Word)) ||| rep u (0xF8000 : Word)))

/-- The levels of the pins if those in `low` are 0 when undriven. -/
def pulledLevels (u : Nat) (low : List Nat) (X : Nat) : Nat :=
  levels u X &&& (((X >>> 15) &&& rep u (0xFF : Word)) ||| rep u (~~~lowMask low))

/-- The levels of the pins if pin `i` is pulled low in the lanes with a flag in `D`. -/
def pullLow (u X D i : Nat) : Nat := levels u X &&& (rep u (BitVec.allOnes 20) ^^^ ((D &&& u) <<< i))

/-- The levels of the pins if pin `i` has the flags in `D`. -/
def setPin (u X D i : Nat) : Nat :=
  if i < 20 then (levels u X &&& rep u (~~~((1 : BitVec 64) <<< i))) ||| ((D &&& u) <<< i) else levels u X

/-- `k m`, with every field of `m` that changes computed first. -/
def forceNode {β : Type _} (m : CanNode) (k : CanNode → β) : β :=
  match m with
  | ⟨tx, rx, bc, sp, bp, id, ac, ph, ds, rn, lb, dl, de, dr, ak⟩ =>
      forceBool bp fun bp => force id fun id => forceBool ac fun ac => force ph fun ph => force ds fun ds =>
      force rn fun rn => forceBool lb fun lb => force dl fun dl => forceBool de fun de => forceBool dr fun dr =>
      force ak fun ak => k ⟨tx, rx, bc, sp, bp, id, ac, ph, ds, rn, lb, dl, de, dr, ak⟩

/-- `forceNode` doesn't change the value. -/
@[simp] theorem forceNode_eq {β : Type _} (m : CanNode) (k : CanNode → β) : forceNode m k = k m := by
  cases m; simp [forceNode]

/-- Whether two nodes are in the same state. -/
def sameNode (m m' : CanNode) : Bool :=
  m.destuffed == m'.destuffed && m.run == m'.run && m.lastBit == m'.lastBit && m.busPrev == m'.busPrev &&
    m.tx == m'.tx && m.rx == m'.rx && m.bitCycles == m'.bitCycles && m.samplePoint == m'.samplePoint &&
    m.idle == m'.idle && m.active == m'.active && m.phase == m'.phase && m.dlc == m'.dlc &&
    m.delimSeen == m'.delimSeen && m.driveLow == m'.driveLow && m.acks == m'.acks

/-- Two nodes that `sameNode` calls the same are equal. -/
theorem eq_of_sameNode {m m' : CanNode} (h : sameNode m m' = true) : m = m' := by
  cases m; cases m'
  simp only [sameNode, Bool.and_eq_true, beq_iff_eq] at h
  simp [h]

/-- The pads of one cycle in every lane, from the levels `E` from outside and `Chip.outs`, and the
environment after it. -/
def Peer.step (u E X : Nat) (p : Peer) : Query × (Bool → Word → Nat × Peer) :=
  match p with
  | .stim => (.none, fun _ _ => (stimPads u E X, p))
  | .loop pairs => (.none, fun _ _ => (wire u (levels u X) pairs, p))
  | .pulled pairs low => (.none, fun _ _ => (wire u (pulledLevels u low X) pairs, p))
  | .slave m =>
      let D := (levels u X >>> m.sda.val) &&& (m.driveLow ^^^ u) &&& u
      let C := (levels u X >>> m.scl.val) &&& u
      (.word (m.query u D C), fun _ w => (m.next u D w).norm fun m => (pullLow u X m.driveLow m.sda.val, .slave m))
  | .target m =>
      -- `H` where the host drives SWDIO, `V` where it drives it high, `L` the level of the line
      force ((levels u X >>> m.swclk.val) &&& u) fun C => force ((X >>> (15 + m.swdio.val)) &&& u) fun H =>
      force ((X >>> m.swdio.val) &&& H) fun V =>
      force (V ||| ((if m.drive then m.level else u) &&& (H ^^^ u))) fun L =>
      (.word (m.query L C), fun _ w => (m.next u L w).norm fun m =>
        (setPin u X (V ||| ((if m.drive then m.level else u) &&& (H ^^^ u))) m.swdio.val, .target m))
  | .can m =>
      (.flag (levelBit u (levels u X) m.tx), fun b _ => forceNode (m.step (b && !m.driveLow)) fun m =>
        (setPin u X (if b && !m.driveLow then u else 0) m.rx, .can m))

/-- `k p`, with the data of `p` computed first. -/
def Peer.norm {β : Type _} (p : Peer) (k : Peer → β) : β :=
  match p with
  | .stim => k .stim
  | .loop pairs => k (.loop pairs)
  | .pulled pairs low => k (.pulled pairs low)
  | .slave m => m.norm fun m => k (.slave m)
  | .target m => m.norm fun m => k (.target m)
  | .can m => forceNode m fun m => k (.can m)

/-- `Peer.norm` doesn't change the value. -/
@[simp] theorem Peer.norm_eq {β : Type _} (p : Peer) (k : Peer → β) : p.norm k = k p := by
  cases p <;> simp [Peer.norm]

/-- Whether two environments differ only in their data, if at all. -/
def Peer.same : Peer → Peer → Bool
  | .stim, .stim => true
  | .loop pairs, .loop pairs' => decide (pairs = pairs')
  | .pulled pairs low, .pulled pairs' low' => decide (pairs = pairs') && decide (low = low')
  | .slave m, .slave m' => m.same m'
  | .target m, .target m' => m.same m'
  | .can m, .can m' => sameNode m m'
  | _, _ => false

/-- Whether two environments are equal. -/
def Peer.isSame : Peer → Peer → Bool
  | .stim, .stim => true
  | .loop pairs, .loop pairs' => decide (pairs = pairs')
  | .pulled pairs low, .pulled pairs' low' => decide (pairs = pairs') && decide (low = low')
  | .slave m, .slave m' => decide (m = m')
  | .target m, .target m' => decide (m = m')
  | .can m, .can m' => sameNode m m'
  | _, _ => false

/-- Two environments that `isSame` calls the same are equal. -/
theorem Peer.eq_of_isSame {p q : Peer} (h : p.isSame q = true) : p = q := by
  cases p <;> cases q <;> simp only [Peer.isSame, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  · rfl
  · rw [h]
  · rw [h.1, h.2]
  · rw [h]
  · rw [h]
  · rw [eq_of_sameNode h]

/-- The environment with the data of `p` in the lanes of `A` and of `q` in the lanes of `B`. -/
def Peer.join (A B : Nat) (p q : Peer) : Peer :=
  match p, q with
  | .slave m, .slave m' => .slave (m.join A B m')
  | .target m, .target m' => .target (m.join A B m')
  | p, _ => p

section Correct

variable {n a : Nat}

/-- In a lane, the joined environment is one of the two. -/
theorem Peer.join_at (ha : a < n) (sched : Nat → List (Nat × BitVec 20)) (T : Nat) {p q : Peer}
    (h : p.same q = true) : (p.join (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)) q).at sched a =
      if flag T a then p.at sched a else q.at sched a := by
  match p, q with
  | .stim, .stim => simp [Peer.join]
  | .loop _, .loop _ => simp only [Peer.same, decide_eq_true_eq] at h; subst h; simp [Peer.join]
  | .pulled _ _, .pulled _ _ =>
      simp only [Peer.same, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [Peer.join]
  | .slave m, .slave m' =>
      simp only [Peer.join, Peer.at, Slave.join_at ha T h]
      cases flag T a <;> rfl
  | .target m, .target m' =>
      simp only [Peer.join, Peer.at, Target.join_at ha T h]
      cases flag T a <;> rfl
  | .can m, .can m' => obtain rfl := eq_of_sameNode h; simp [Peer.join]

/-- Bit `i` of a vector that is put together pin by pin. -/
theorem getLsbD_pads (f : Nat → Prop) [DecidablePred f] {i : Nat} (hi : i < 20) :
    ((List.range 20).foldl (fun acc p => if f p then acc ||| ((1 : BitVec 20) <<< p) else acc) 0).getLsbD i =
      decide (f i) := by
  have key : ∀ (l : List Nat) (z : BitVec 20),
      (l.foldl (fun acc p => if f p then acc ||| ((1 : BitVec 20) <<< p) else acc) z).getLsbD i =
        (z.getLsbD i || l.any fun p => decide (p = i) && decide (f p)) := by
    intro l
    induction l with
    | nil => intro z; simp
    | cons p l ih =>
        intro z
        rw [List.foldl_cons, ih, List.any_cons, ← Bool.or_assoc]
        congr 1
        by_cases hp : f p
        · have : ((1 : BitVec 20) <<< p).getLsbD i = decide (p = i) := by
            rw [BitVec.getLsbD_shiftLeft]
            by_cases h : p = i
            · subst h; simp [hi]
            · by_cases h2 : i < p
              · simp [h, h2]
              · have h3 : i - p ≠ 0 := by omega
                simp [hi, h, h2, h3]
          simp only [hp, ite_true, BitVec.getLsbD_or, this, decide_true, Bool.and_true]
        · simp [hp]
  rw [key]
  rw [Bool.eq_iff_iff]
  simp
  exact ⟨fun ⟨x, _, h1, h2⟩ => h1 ▸ h2, fun h => ⟨i, hi, rfl, h⟩⟩

/-- In a lane, `levelBit` is bit `s` of the levels `L`, and high for an `s` past the 64 bits of the
lane. -/
theorem testBit_levelBit (ha : a < n) (L s : Nat) :
    (levelBit (ones n) L s).testBit (64 * a) = if s < 64 then L.testBit (64 * a + s) else true := by
  unfold levelBit
  split
  · have := flag_ones ha
    simp only [flag] at this
    simp [Nat.testBit_shiftRight, this, Nat.add_comm]
  · exact flag_ones ha

/-- In a lane, `levelBit` moved to the place of pin `d` has the level of pin `s` there and 0 at
every other pin. If `s` isn't a bit of a lane, the level is high. -/
theorem testBit_levelBit_shift (ha : a < n) (L s : Nat) {d i : Nat} (hd : d < 20) (hi : i < 20) :
    (levelBit (ones n) L s <<< d).testBit (64 * a + i) =
      (decide (d = i) && if s < 64 then L.testBit (64 * a + s) else true) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : d = i
  · subst h
    have : 64 * a + d - d = 64 * a := by omega
    rw [this, testBit_levelBit ha]
    simp
  · have hz : ∀ p, p % 64 ≠ 0 → (levelBit (ones n) L s).testBit p = false := by
      intro p hp
      have ho : (ones n).testBit p = false := by
        rw [← lane_index p, testBit_ones (Nat.mod_lt _ (by decide))]
        simp [hp]
      unfold levelBit
      split <;> simp [ho]
    by_cases hle : d ≤ 64 * a + i
    · rw [hz _ (by omega)]
      simp [h]
    · simp [h, hle]

/-- `wire` gives pad `i` the level of the pin that it's connected to. -/
theorem testBit_wire (ha : a < n) (L : Nat) (lvl : Nat → Bool)
    (h : ∀ s, (if s < 64 then L.testBit (64 * a + s) else true) = lvl s) {i : Nat} (hi : i < 20) :
    ∀ pairs : List (Nat × Nat), (wire (ones n) L pairs).testBit (64 * a + i) =
      match pairs.find? (fun (_, d) => d = i) with
      | some (s, _) => lvl s
      | none => lvl i
  | [] => by
      have := h i
      simp only [show i < 64 by omega, ite_true] at this
      simpa [wire] using this
  | (s, d) :: rest => by
      have ih := testBit_wire ha L lvl h hi rest
      unfold wire
      have hm : (~~~((1 : BitVec 64) <<< d)).getLsbD i = !decide (d = i) := by
        rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
        by_cases hdi : d = i
        · subst hdi; simp [show d < 64 by omega]
        · by_cases h2 : i < d
          · simp [hdi, h2, show i < 64 by omega]
          · have h3 : i - d ≠ 0 := by omega
            simp [hdi, h2, h3, show i < 64 by omega]
      by_cases hd : d < 20
      · simp only [hd, ite_true]
        rw [Nat.testBit_or, Nat.testBit_and, ih, testBit_rep (by decide) (by omega) ha, hm,
          testBit_levelBit_shift ha L s hd hi, h s]
        by_cases hdi : d = i
        · subst hdi; simp
        · simp [hdi]
      · have hdi : ¬ d = i := by omega
        simp only [hd, ite_false]
        rw [ih]
        simp [hdi]

/-- In a lane, `levels` has the level that the chip gives pin `s`, for any `s`, those above 14
included. -/
theorem levels_spec (ha : a < n) (X s : Nat) :
    (if s < 64 then (levels (ones n) X).testBit (64 * a + s) else true) = drivenLevel (outAt X a) s := by
  split
  · exact testBit_levels ha X (by assumption)
  · simp [drivenLevel, show ¬ s < 8 by omega, show ¬ s < 15 by omega]

/-- The mask of the pins that are pulled down, bit by bit. -/
theorem getLsbD_lowMask (low : List Nat) {i : Nat} (hi : i < 64) :
    (lowMask low).getLsbD i = (decide (i < 8) && decide (i ∈ low)) := by
  have key : ∀ (l : List Nat) (z : BitVec 64),
      (l.foldl (fun acc s => if s < 8 then acc ||| ((1 : BitVec 64) <<< s) else acc) z).getLsbD i =
        (z.getLsbD i || (decide (i < 8) && decide (i ∈ l))) := by
    intro l
    induction l with
    | nil => intro z; simp
    | cons p l ih =>
        intro z
        rw [List.foldl_cons, ih]
        have : ((1 : BitVec 64) <<< p).getLsbD i = decide (i = p) := by
          rw [BitVec.getLsbD_shiftLeft]
          by_cases h : i = p
          · subst h; simp [hi]
          · by_cases h2 : i < p
            · simp [h, h2]
            · have h3 : i - p ≠ 0 := by omega
              simp [hi, h, h2, h3]
        by_cases hp : p < 8
        · simp only [hp, ite_true, BitVec.getLsbD_or, this, List.mem_cons]
          by_cases hip : i = p
          · subst hip; simp [hp]
          · simp [hip]
        · have hip : i < 8 → ¬ i = p := by omega
          simp only [hp, ite_false, List.mem_cons]
          by_cases h8 : i < 8
          · simp [h8, hip h8]
          · simp [h8]
  rw [lowMask, key]
  simp

/-- In a lane, a pin that is pulled down and not driven is low, and the others are as before. -/
theorem pulledLevels_spec (ha : a < n) (low : List Nat) (X s : Nat) :
    (if s < 64 then (pulledLevels (ones n) low X).testBit (64 * a + s) else true) =
      if s < 8 ∧ ¬(outAt X a).uioOe.getLsbD s ∧ s ∈ low then false else drivenLevel (outAt X a) s := by
  by_cases hs : s < 64
  · have h2 : ∀ i, i < 64 → (0xFF : Word).getLsbD i = decide (i < 8) := by decide
    have e1 : 15 + (64 * a + s) = 64 * a + (15 + s) := by omega
    simp only [hs, ite_true, pulledLevels, Nat.testBit_and, Nat.testBit_or, testBit_levels ha X hs,
      Nat.testBit_shiftRight, testBit_rep (by decide : 32 ≤ 64) hs ha,
      testBit_rep (by decide : 64 ≤ 64) hs ha, h2 s hs, BitVec.getLsbD_not, getLsbD_lowMask low hs, e1]
    have ho : (outAt X a).uioOe.getLsbD s = (decide (s < 8) && X.testBit (64 * a + (15 + s))) := by
      simp [outAt, getLsbD_field]
    rw [ho]
    by_cases h8 : s < 8 <;> by_cases hl : s ∈ low <;> cases X.testBit (64 * a + (15 + s)) <;>
      simp [h8, hl]
  · simp [hs, drivenLevel, show ¬ s < 8 by omega, show ¬ s < 15 by omega]

/-- In a lane, a pad has the chip's level if the chip drives it, and the stimulus's level if not. -/
theorem testBit_stimPads (ha : a < n) (E X : Nat) {i : Nat} (hi : i < 20) :
    (stimPads (ones n) E X).testBit (64 * a + i) =
      if i < 8 ∧ (outAt X a).uioOe.getLsbD i then (outAt X a).uioOut.getLsbD i
      else if i ≥ 8 ∧ i < 15 then (outAt X a).uoOut.getLsbD (i - 8)
      else (get 20 E a).getLsbD i := by
  have h1 : ∀ i, i < 20 → (0xFF : Word).getLsbD i = decide (i < 8) := by decide
  have h2 : ∀ i, i < 20 → (0x7F00 : Word).getLsbD i = decide (8 ≤ i ∧ i < 15) := by decide
  have h3 : ∀ i, i < 20 → (0xF8000 : Word).getLsbD i = decide (15 ≤ i) := by decide
  have e1 : 15 + (64 * a + i) = 64 * a + (15 + i) := by omega
  simp only [stimPads, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    testBit_rep (by decide : 32 ≤ 64) (by omega : i < 64) ha, h1 i hi, h2 i hi, h3 i hi, e1, outAt,
    getLsbD_field, getLsbD_get]
  by_cases h8 : i < 8
  · simp [h8, hi, show ¬ 8 ≤ i by omega, show ¬ 15 ≤ i by omega]
    cases X.testBit (64 * a + (15 + i)) <;> simp
  · by_cases h15 : i < 15
    · simp [h8, h15, show 8 ≤ i by omega, show ¬ 15 ≤ i by omega, show i - 8 < 7 by omega,
        show 8 + (i - 8) = i by omega]
    · simp [h8, h15, hi, show 15 ≤ i by omega]

/-- In a lane, pin `j` is low if its flag is set, and the others are as before. -/
theorem testBit_pullLow (ha : a < n) (X D : Nat) {i j : Nat} (hi : i < 20) (hj : j < 20) :
    (pullLow (ones n) X D j).testBit (64 * a + i) = (drivenLevel (outAt X a) i && !(decide (i = j) && flag D a)) := by
  have hm : (D &&& ones n) &&& ones n = D &&& ones n := by rw [Nat.and_assoc, Nat.and_self]
  rw [pullLow, Nat.testBit_and, Nat.testBit_xor, testBit_levels ha X (by omega), testBit_rep (by decide) (by omega) ha,
    testBit_flag_shl hm (by omega) (by omega), flag_and, flag_ones ha, BitVec.getLsbD_allOnes]
  simp [hi]

/-- In a lane, pin `j` has the level of its flag, and the others are as before. -/
theorem testBit_setPin (ha : a < n) (X D j : Nat) {i : Nat} (hi : i < 20) :
    (setPin (ones n) X D j).testBit (64 * a + i) = if i = j then flag D a else drivenLevel (outAt X a) i := by
  have hm : (D &&& ones n) &&& ones n = D &&& ones n := by rw [Nat.and_assoc, Nat.and_self]
  unfold setPin
  split
  · have hb : (~~~((1 : BitVec 64) <<< j)).getLsbD i = !decide (i = j) := by
      rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
      by_cases hij : i = j
      · subst hij; simp [show i < 64 by omega]
      · by_cases h2 : i < j
        · simp [hij, h2, show i < 64 by omega]
        · have h3 : i - j ≠ 0 := by omega
          simp [hij, h2, h3, show i < 64 by omega]
    rw [Nat.testBit_or, Nat.testBit_and, testBit_levels ha X (by omega), testBit_rep (by decide) (by omega) ha, hb,
      testBit_flag_shl hm (by omega) (by omega), flag_and, flag_ones ha]
    by_cases hij : i = j <;> simp [hij]
  · rw [testBit_levels ha X (by omega)]
    simp [show ¬ i = j by omega]

/-- **One cycle of what is connected.** In every lane that gives the answer, the pads and the next
environment are those of `Env.pads`. `E` has the level of that lane's stimulus in this cycle. -/
theorem Peer.step_at (ha : a < n) (sched : Nat → List (Nat × BitVec 20)) (E X cycle : Nat) (p : Peer)
    (hE : get 20 E a = extAt (sched a) cycle) {b : Bool} {w : Word}
    (h : (p.step (ones n) E X).1.Holds a b w) :
    let r := (p.step (ones n) E X).2 b w
    (get 20 r.1 a, r.2.at sched a) = (p.at sched a).pads cycle (outAt X a) := by
  cases p with
  | stim =>
      simp only [Peer.step, Peer.at, Env.pads, Prod.mk.injEq, and_true]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_pads _ hi, getLsbD_get, testBit_stimPads ha E X hi, hE]
      simp [hi, extAt]
  | loop pairs =>
      simp only [Peer.step, Peer.at, Env.pads, Prod.mk.injEq, and_true]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_pads _ hi, getLsbD_get,
        testBit_wire ha (levels (ones n) X) (drivenLevel (outAt X a)) (levels_spec ha X) hi]
      simp [hi]
      cases List.find? (fun x => decide (x.2 = i)) pairs <;> rfl
  | pulled pairs low =>
      simp only [Peer.step, Peer.at, Env.pads, Prod.mk.injEq, and_true]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_pads _ hi, getLsbD_get,
        testBit_wire ha (pulledLevels (ones n) low X) _ (pulledLevels_spec ha low X) hi]
      simp [hi]
      cases List.find? (fun x => decide (x.2 = i)) pairs <;> rfl

  | slave m =>
      have hl : ∀ i, i < 20 → flag (levels (ones n) X >>> i) a = drivenLevel (outAt X a) i := by
        intro i hi
        rw [flag, Nat.testBit_shiftRight, Nat.add_comm, testBit_levels ha X (by omega)]
      have hd : ∀ i : Fin 8, drivenLevel (outAt X a) i =
          !((outAt X a).uioOe.getLsbD i && !(outAt X a).uioOut.getLsbD i) := by
        intro i; simp only [drivenLevel, i.isLt, ite_true]
        cases (outAt X a).uioOe.getLsbD i <;> cases (outAt X a).uioOut.getLsbD i <;> rfl
      obtain ⟨h1, -⟩ := Slave.next_at ha m (D := (levels (ones n) X >>> m.sda.val) &&& (m.driveLow ^^^ ones n) &&& ones n)
        (C := (levels (ones n) X >>> m.scl.val) &&& ones n) (by rw [Nat.and_assoc, Nat.and_self])
        (by rw [Nat.and_assoc, Nat.and_self]) h
      simp only [flag_and, flag_xor, flag_ones ha, hl _ (show m.sda.val < 20 by omega), hl _ (show m.scl.val < 20 by omega)] at h1
      simp only [Peer.step, Slave.norm_eq, Peer.at, Env.pads, h1]
      have hs : (Slave.next (ones n) m ((levels (ones n) X >>> m.sda.val) &&& (m.driveLow ^^^ ones n) &&& ones n) w).sda = m.sda :=
        Slave.next_sda ..
      have e1 : (m.at a).sda = m.sda.val := rfl
      have e2 : (m.at a).scl = m.scl.val := rfl
      have e3 : (m.at a).driveLow = flag m.driveLow a := rfl
      rw [e1, e2, e3]
      have hstep : (m.at a).step (decide (¬((outAt X a).uioOe.getLsbD m.sda.val = true ∧ ¬(outAt X a).uioOut.getLsbD m.sda.val = true) ∧
            ¬flag m.driveLow a = true))
          (decide ¬((outAt X a).uioOe.getLsbD m.scl.val = true ∧ ¬(outAt X a).uioOut.getLsbD m.scl.val = true)) =
          (Slave.next (ones n) m ((levels (ones n) X >>> m.sda.val) &&& (m.driveLow ^^^ ones n) &&& ones n) w).at a := by
        rw [h1]
        congr 1
        · rw [hd]
          cases (outAt X a).uioOe.getLsbD m.sda.val <;> cases (outAt X a).uioOut.getLsbD m.sda.val <;>
            cases flag m.driveLow a <;> rfl
        · rw [hd]
          cases (outAt X a).uioOe.getLsbD m.scl.val <;> cases (outAt X a).uioOut.getLsbD m.scl.val <;> rfl
      rw [hstep, ← h1]
      generalize Slave.next (ones n) m ((levels (ones n) X >>> m.sda.val) &&& (m.driveLow ^^^ ones n) &&& ones n) w = m' at hs ⊢
      rw [Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have e4 : (m'.at a).driveLow = flag m'.driveLow a := rfl
      rw [getLsbD_pads _ hi, getLsbD_get, testBit_pullLow ha X _ hi (by omega), hs, e4]
      by_cases h1 : i = m.sda.val
      · subst h1
        rw [hd]
        simp only [hi, decide_true, Bool.true_and, ite_true]
        cases (outAt X a).uioOe.getLsbD m.sda.val <;> cases (outAt X a).uioOut.getLsbD m.sda.val <;>
          cases flag m'.driveLow a <;> rfl
      · by_cases h2 : i = m.scl.val
        · subst h2
          rw [hd]
          simp only [hi, h1, decide_true, Bool.true_and, ite_true, ite_false]
          cases (outAt X a).uioOe.getLsbD m.scl.val <;> cases (outAt X a).uioOut.getLsbD m.scl.val <;> rfl
        · simp [hi, h1, h2]
  | target m =>
      have hC : flag ((levels (ones n) X >>> m.swclk.val) &&& ones n) a = drivenLevel (outAt X a) m.swclk := by
        rw [flag_and, flag_ones ha, Bool.and_true, flag, Nat.testBit_shiftRight, Nat.add_comm, testBit_levels ha X (by omega)]
      have hH : flag ((X >>> (15 + m.swdio.val)) &&& ones n) a = (outAt X a).uioOe.getLsbD m.swdio.val := by
        rw [flag_and, flag_ones ha, Bool.and_true, flag, Nat.testBit_shiftRight, Nat.add_comm, outAt, getLsbD_field]
        simp
      have hV : flag ((X >>> m.swdio.val) &&& ((X >>> (15 + m.swdio.val)) &&& ones n)) a =
          ((outAt X a).uioOut.getLsbD m.swdio.val && (outAt X a).uioOe.getLsbD m.swdio.val) := by
        rw [flag_and, hH, flag, Nat.testBit_shiftRight, Nat.add_comm]
        simp only [outAt, getLsbD_field, m.swdio.isLt, decide_true, Bool.true_and, Nat.zero_add]
      have line : ∀ (d : Bool) (l : Nat), flag (((X >>> m.swdio.val) &&& ((X >>> (15 + m.swdio.val)) &&& ones n)) |||
          ((if d then l else ones n) &&& (((X >>> (15 + m.swdio.val)) &&& ones n) ^^^ ones n))) a =
          if (outAt X a).uioOe.getLsbD m.swdio.val then (outAt X a).uioOut.getLsbD m.swdio.val
          else if d then flag l a else true := by
        intro d l
        rw [flag_or, hV, flag_and, flag_xor, hH, flag_ones ha]
        cases d <;> cases (outAt X a).uioOe.getLsbD m.swdio.val <;> simp [flag_ones ha]
      simp only [Peer.step, force_eq] at h ⊢
      obtain ⟨h1, -⟩ := Target.next_at ha m (by rw [Nat.and_assoc, Nat.and_self]) h
      rw [hC, line] at h1
      simp only [Target.norm_eq, Peer.at, Env.pads]
      have e1 : (m.at a).swdio = m.swdio.val := rfl
      have e2 : (m.at a).swclk = m.swclk.val := rfl
      have e3 : (m.at a).drive = m.drive := rfl
      have e4 : (m.at a).level = flag m.level a := rfl
      rw [e1, e2, e3, e4, ← h1, (Target.next_pins ..).1]
      generalize Target.next (ones n) m _ w = m'
      rw [Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_pads _ hi, getLsbD_get, testBit_setPin ha X _ _ hi, line]
      have e5 : (m'.at a).drive = m'.drive := rfl
      have e6 : (m'.at a).level = flag m'.level a := rfl
      rw [e5, e6]
      by_cases h1 : i = m.swdio.val
      · simp [h1, show m.swdio.val < 20 by omega]
      · simp [hi, h1]
  | can m =>
      have h : flag (levelBit (ones n) (levels (ones n) X) m.tx) a = b := h
      rw [flag, testBit_levelBit ha, levels_spec ha] at h
      simp only [Peer.step, forceNode_eq, Peer.at, Env.pads, h]
      have e : (decide (b = true ∧ ¬m.driveLow = true)) = (b && !m.driveLow) := by
        cases b <;> cases m.driveLow <;> rfl
      rw [e]
      have hrx : (m.step (b && !m.driveLow)).rx = m.rx := by
        simp only [CanNode.step]
        repeat' split
        all_goals rfl
      rw [Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [getLsbD_pads _ hi, getLsbD_get, testBit_setPin ha X _ _ hi, hrx]
      by_cases h1 : i = m.rx
      · simp only [h1, ite_true]
        cases b <;> cases (m.step _).driveLow <;> simp [flag_ones ha, ← h1, hi]
      · simp [hi, h1]

end Correct

end Corollary.Lanes
