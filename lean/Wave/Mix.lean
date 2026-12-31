import Corollary.Lanes.Chip

/-!
# When can we add runs?

With the data that it carries, a state machine does nothing but shift, mask, invert and add modulo
2. So if several runs are steered the same way, which means that they execute the same instructions
at the same time, the exclusive or of an odd number of them is itself a run.

`Corollary.Lanes` keeps many runs side by side in the lanes of big numbers. `mix w S X` is the
exclusive or of the `w`-bit words in the lanes `S` of `X`, and `Odd n S` says that `S` has an odd
number of lanes, all below `n`. `tick_mix` is the principle for one execution cycle of any program:
if `answerTick` finds that every lane is steered the same way, the packed cycle is `SM.tick` on the
mixed state too.

With payload 0 in lane 0 and the payload with only bit `i` set in lane `i + 1`, every payload is the
mix of an odd set of lanes. That's how `n + 1` runs settle all `2 ^ n` payloads.
-/

namespace Wave

open Corollary Corollary.Lanes

/-! ## Odd sets of lanes -/

/-- An odd number of lanes, all below `n`. -/
inductive Odd (n : Nat) : List Nat → Prop
  | one {a : Nat} (ha : a < n) : Odd n [a]
  | more {a b : Nat} {S : List Nat} (ha : a < n) (hb : b < n) (hS : Odd n S) : Odd n (a :: b :: S)

/-- The exclusive or of the words in the lanes `S`. -/
def mix (w : Nat) (S : List Nat) (X : Nat) : BitVec w := S.foldr (fun a v => get w X a ^^^ v) 0

/-- The mix of a list of lanes, with the first one taken apart. -/
theorem mix_cons (w a : Nat) (S : List Nat) (X : Nat) : mix w (a :: S) X = get w X a ^^^ mix w S X := rfl

/-- The mix of one lane is its word. -/
@[simp] theorem mix_one (w a : Nat) (X : Nat) : mix w [a] X = get w X a := by simp [mix]

/-- A function that adding modulo 2 passes through, up to a constant. -/
def Affine {v w : Nat} (f : BitVec v → BitVec w) : Prop :=
  ∀ x y z, f (x ^^^ (y ^^^ z)) = f x ^^^ (f y ^^^ f z)

/-- A function of two words that adding modulo 2 passes through, up to a constant. -/
def Affine₂ {v v' w : Nat} (f : BitVec v → BitVec v' → BitVec w) : Prop :=
  ∀ x y z x' y' z', f (x ^^^ (y ^^^ z)) (x' ^^^ (y' ^^^ z')) = f x x' ^^^ (f y y' ^^^ f z z')

section
variable {n : Nat} {S : List Nat} (hS : Odd n S)
include hS

/-- What an affine function does in every lane, it does to the mix. -/
theorem Odd.map {v w : Nat} {f : BitVec v → BitVec w} (hf : Affine f) {X Y : Nat}
    (h : ∀ a, a < n → get w Y a = f (get v X a)) : mix w S Y = f (mix v S X) := by
  induction hS with
  | one ha => simp [h _ ha]
  | more ha hb _ ih => rw [mix_cons, mix_cons, mix_cons, mix_cons, hf, h _ ha, h _ hb, ih]

/-- What an affine function of two words does in every lane, it does to the mix. -/
theorem Odd.map₂ {v v' w : Nat} {f : BitVec v → BitVec v' → BitVec w} (hf : Affine₂ f) {X X' Y : Nat}
    (h : ∀ a, a < n → get w Y a = f (get v X a) (get v' X' a)) : mix w S Y = f (mix v S X) (mix v' S X') := by
  induction hS with
  | one ha => simp [h _ ha]
  | more ha hb _ ih => rw [mix_cons, mix_cons, mix_cons, mix_cons, mix_cons, mix_cons, hf, h _ ha, h _ hb, ih]

/-- A word that is the same in every lane is the mix. -/
theorem Odd.const {w : Nat} {X : Nat} {v : BitVec w} (h : ∀ a, a < n → get w X a = v) : mix w S X = v :=
  hS.map (f := fun _ : BitVec w => v) (X := X) (fun _ _ _ => by simp) h

/-- The same word in every lane mixes to that word. -/
theorem mix_rep {w : Nat} (hw : w ≤ 64) (v : BitVec w) : mix w S (rep (ones n) v) = v :=
  hS.const fun _ ha => get_rep hw ha v

end

/-- Zeros mix to zero. -/
@[simp] theorem mix_zero (w : Nat) : ∀ S : List Nat, mix w S 0 = 0
  | [] => rfl
  | a :: S => by rw [mix_cons, mix_zero w S, get_zero]; simp

/-- The mix of an exclusive or is the exclusive or of the mixes. -/
theorem mix_xor (w : Nat) (X Y : Nat) : ∀ S : List Nat, mix w S (X ^^^ Y) = mix w S X ^^^ mix w S Y
  | [] => by simp [mix]
  | a :: S => by rw [mix_cons, mix_xor w X Y S, mix_cons, mix_cons, get_xor]; ac_rfl

/-! ## The operations of a state machine are affine -/

/-- Any function of one bit is affine. -/
theorem affine_bool (g : Bool → Bool) (a b c : Bool) : g (a ^^ (b ^^ c)) = (g a ^^ (g b ^^ g c)) := by
  cases h0 : g false <;> cases h1 : g true <;> cases a <;> cases b <;> cases c <;> simp [h0, h1]

/-- In the mask for the low `k` bits, the bits below `k` are set and the others aren't. -/
theorem lowMask_bit {k i : Nat} (hk : k ≤ 32) : (Corollary.lowMask k).getLsbD i = decide (i < k) := by
  rw [Corollary.lowMask, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  exact decide_eq_decide.mpr (by omega)

/-- The exclusive or of two words, rotated to the left, is that of the rotated words. -/
theorem rotateLeft_xor {w : Nat} (x y : BitVec w) (r : Nat) :
    (x ^^^ y).rotateLeft r = x.rotateLeft r ^^^ y.rotateLeft r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor]
  by_cases h : i < r % w <;> simp [h, hi]

/-- The exclusive or of two words, rotated to the right, is that of the rotated words. -/
theorem rotateRight_xor {w : Nat} (x y : BitVec w) (r : Nat) :
    (x ^^^ y).rotateRight r = x.rotateRight r ^^^ y.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  by_cases h : i < w - r % w <;> simp [h, hi]

/-- Rotating is affine. -/
theorem affine_rotateRight {w : Nat} (r : Nat) : Affine fun x : BitVec w => x.rotateRight r := fun x y z => by
  simp only [rotateRight_xor]

/-- Shifting in is affine. -/
theorem affine_shiftIn (right : Bool) {k : Nat} (hk : k ≤ 32) :
    Affine₂ fun isr v : Word => Corollary.shiftIn right isr k v := by
  intro x y z x' y' z'
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases right with
  | false =>
      simp only [Corollary.shiftIn, Bool.false_eq_true, ite_false, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and,
        BitVec.getLsbD_shiftLeft, lowMask_bit hk]
      by_cases h : i < k <;> simp [h, hi]
  | true =>
      have h0 : ¬ i < 32 - k → ∀ x : Word, x.getLsbD (k + i) = false := fun h x => BitVec.getLsbD_of_ge x _ (by omega)
      simp only [Corollary.shiftIn, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft]
      by_cases h : i < 32 - k
      · simp [h]
      · simp [h, hi, h0 h]

/-- The first part of what `shiftOut` gives is affine. -/
theorem affine_shiftOut_fst (right : Bool) (k : Nat) : Affine fun osr : Word => (Corollary.shiftOut right osr k).1 := by
  intro x y z
  cases right
  · simp only [Corollary.shiftOut, Bool.false_eq_true, ite_false, BitVec.ushiftRight_xor_distrib]
  · simp only [Corollary.shiftOut, ite_true]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases (Corollary.lowMask k).getLsbD i <;> simp

/-- The second part of what `shiftOut` gives is affine. -/
theorem affine_shiftOut_snd (right : Bool) (k : Nat) : Affine fun osr : Word => (Corollary.shiftOut right osr k).2 := by
  intro x y z
  cases right
  · simp only [Corollary.shiftOut, Bool.false_eq_true, ite_false, BitVec.shiftLeft_xor_distrib]
  · simp only [Corollary.shiftOut, ite_true, BitVec.ushiftRight_xor_distrib]

/-- Writing pins is affine in the value and the old pins together. -/
theorem affine_writePins (base : BitVec 5) (count : Nat) : Affine₂ fun v pins : Word => Corollary.writePins base count v pins := by
  intro x y z x' y' z'
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Corollary.writePins, rotateLeft_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases ((Corollary.lowMask count).rotateLeft base.toNat).getLsbD i <;> simp

/-- The CRC is affine in the bit that goes in and the old register together. -/
theorem affine_crcFeed (cfg : SMConfig) (en : Bool) (k : Nat) :
    Affine₂ fun v crc : Word => Corollary.crcFeed cfg en k (v.getLsbD 0) crc := by
  have hb : ∀ a b c a' b' c' : Bool, ((a ^^ (b ^^ c)) != (a' ^^ (b' ^^ c'))) = ((a != a') ^^ ((b != b') ^^ (c != c'))) := by decide
  have hp : ∀ (p : Word) (a b c : Bool), (if (a ^^ (b ^^ c)) = true then p else 0) =
      (if a = true then p else 0) ^^^ ((if b = true then p else 0) ^^^ (if c = true then p else 0)) := by
    intro p a b c; cases a <;> cases b <;> cases c <;> simp
  intro x y z x' y' z'
  simp only [Corollary.crcFeed]
  split
  · simp only [Corollary.crcStep]
    cases cfg.shift.crcRight
    · simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_xor, hb, hp, BitVec.shiftLeft_xor_distrib]
      ac_rfl
    · simp only [ite_true, BitVec.getLsbD_xor, hb, hp, BitVec.ushiftRight_xor_distrib]
      ac_rfl
  · rfl

/-- What a `mov` does on the way is affine. -/
theorem affine_movApply (op : MovOp) : Affine (Corollary.movApply op) := by
  intro x y z
  cases op with
  | none => rfl
  | reserved3 => rfl
  | invert =>
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [Corollary.movApply, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
      exact affine_bool not _ _ _
  | reverse =>
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [Corollary.movApply, BitVec.getLsbD_reverse, BitVec.getMsbD_xor, BitVec.getLsbD_xor]

/-! ## Mixed states -/

end Wave

namespace Corollary.Lanes

/-- The machine whose data are the mixes of the lanes `S`. With one lane it is `Mach.at`. -/
def Mach.mix (S : List Nat) (s : Mach) : SMState :=
  { pc := s.pc, x := Wave.mix 32 S s.x, y := Wave.mix 32 S s.y, isr := Wave.mix 32 S s.isr, osr := Wave.mix 32 S s.osr
    isrCnt := s.isrCnt, osrCnt := s.osrCnt, delay := s.delay, execPending := s.execPending
    hostExec := s.hostExec, irqSetDone := s.irqSetDone, stalled := s.stalled
    tx := ⟨s.tx.map (Wave.mix 32 S)⟩, rx := ⟨s.rx.map (Wave.mix 32 S)⟩, divCount := s.divCount
    crc := Wave.mix 32 S s.crc, txOver := s.txOver, rxUnder := s.rxUnder, rxStall := s.rxStall
    txStall := s.txStall }

/-- The shared state whose pins are the mixes of the lanes `S`. -/
def Pins.mix (S : List Nat) (p : Pins) : Shared :=
  { pinsOut := Wave.mix 32 S p.out, pinsDir := Wave.mix 32 S p.dir, irq := p.irq }

/-- The result of an instruction with the data mixed. -/
def Res.mix (S : List Nat) (r : Res) : ExecResult :=
  { s := r.s.mix S, sh := r.sh.mix S, stalled := r.stalled, jumpTo := r.jumpTo, execNext := r.execNext }

end Corollary.Lanes

namespace Wave

open Corollary Corollary.Lanes

/-! ## Is every lane steered the same way? -/

/-- The word in the lanes of `X`, if it is the same in all of them. -/
def same (u X : Nat) : Option Word := if X = X % 2 ^ 32 * u then some (BitVec.ofNat 32 X) else none

/-- The flag in the lanes of `L`, if it is the same in all of them. -/
def sameFlag (u L : Nat) : Option Bool := if L &&& u = 0 then some false else if L &&& u = u then some true else none

/-- If `same` gives a word, every lane has it. -/
theorem same_spec {n X : Nat} {v : Word} (h : same (ones n) X = some v) : ∀ a, a < n → get 32 X a = v := by
  intro a ha
  unfold same at h
  split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    have : X = rep (ones n) (BitVec.ofNat 32 X) := by rw [rep, BitVec.toNat_ofNat]; exact he
    rw [this, get_rep (by decide) ha, ← this]
  · exact absurd h (by simp)

/-- If `sameFlag` gives a flag, every lane has it. -/
theorem sameFlag_spec {n L : Nat} {b : Bool} (h : sameFlag (ones n) L = some b) : ∀ a, a < n → flag L a = b := by
  intro a ha
  have hf : flag (L &&& ones n) a = flag L a := by rw [flag_and, flag_ones ha, Bool.and_true]
  unfold sameFlag at h
  split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    rw [← hf, he, flag_zero]
  · split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      rw [← hf, he, flag_ones ha]
    · exact absurd h (by simp)

/-- Whether the words in the lanes of `X` are not zero, if the same is true of every odd sum of
them: all of them are zero, or one of the bits is set in each. -/
def nonzero (u X : Nat) : Option Bool :=
  if X = 0 then some false else if (List.range 32).any fun k => decide ((X >>> k) &&& u = u) then some true else none

/-- What the answer means: all words are 0, or one bit is set in every lane. -/
theorem nonzero_spec {n X : Nat} {b : Bool} (h : nonzero (ones n) X = some b) :
    (X = 0 ∧ b = false) ∨ b = true ∧ ∃ k, k < 32 ∧ ∀ a, a < n → flag (X >>> k) a = true := by
  unfold nonzero at h
  split at h
  · rename_i h0
    exact .inl ⟨h0, (Option.some.inj h).symm⟩
  · split at h
    · rename_i h1
      obtain ⟨k, hk, he⟩ := List.any_eq_true.mp h1
      refine .inr ⟨(Option.some.inj h).symm, k, List.mem_range.mp hk, fun a ha => ?_⟩
      have hf : flag ((X >>> k) &&& ones n) a = flag (X >>> k) a := by rw [flag_and, flag_ones ha, Bool.and_true]
      rw [← hf, of_decide_eq_true he, flag_ones ha]
    · exact absurd h (by simp)

/-- The answer to the question an operation asks about the data, if no lane differs in it and no sum
of lanes can. A `jmp` that asks whether a register is zero, or whether X and Y differ, may do so
about words that are not the same in all lanes, as long as one bit settles it. If it counts down as
well, the register has to be the same: the decrement is not affine. -/
def answer (u : Nat) (cfg : SMConfig) (view : Nat) (s : Mach) : Op → Option (Bool × Word)
  | .jmp cond _ =>
      match cond with
      | .notX => (nonzero u s.x).map fun b => (b, 0)
      | .notY => (nonzero u s.y).map fun b => (b, 0)
      | .decX => (same u s.x).map fun v => (v != 0, 0)
      | .decY => (same u s.y).map fun v => (v != 0, 0)
      | .xNeY => (nonzero u (s.x ^^^ s.y)).map fun b => (b, 0)
      | .pin => (sameFlag u (view >>> (cfg.exec.jmpPin.toNat % 32))).map fun b => (b, 0)
      | .always | .notOsre => some (false, 0)
  | .wait _ src idx =>
      match src with
      | .gpio => (sameFlag u (view >>> (idx.toNat % 32))).map fun b => (b, 0)
      | .pin => (sameFlag u (view >>> ((cfg.pins.inBase.toNat + idx.toNat) % 32))).map fun b => (b, 0)
      | .irq | .reserved3 => some (false, 0)
  | .out dst count =>
      match dst with
      | .pc | .exec =>
          if cfg.shift.autopull ∧ s.osrCnt ≥ thresh cfg.shift.pullThresh then some (false, 0)
          else (same u (outWord u cfg s count)).map fun w => (false, w)
      | _ => some (false, 0)
  | .mov dst op src =>
      match dst with
      | .pc | .exec => (same u (movApply u op (movSource u cfg view s src))).map fun w => (false, w)
      | _ => some (false, 0)
  | _ => some (false, 0)

/-! ## One operation -/

section Correct

variable {n : Nat} {S : List Nat} (hS : Odd n S)
include hS

/-- A bit that is the same in every lane is the same in the mix. -/
theorem mix_flag {X k : Nat} {b : Bool} (hk : k < 32) (h : ∀ a, a < n → flag (X >>> k) a = b) :
    (mix 32 S X).getLsbD k = b := by
  have key : ∀ T : List Nat, Odd n T → (mix 32 T X).getLsbD k = b := by
    intro T hT
    induction hT with
    | one ha => rw [mix_one, ← flag_shiftRight hk]; exact h _ ha
    | more ha hb _ ih =>
        rw [mix_cons, mix_cons, BitVec.getLsbD_xor, BitVec.getLsbD_xor, ih, ← flag_shiftRight hk, ← flag_shiftRight hk, h _ ha, h _ hb]
        cases b <;> rfl
  exact key S hS

/-- If `nonzero` has an answer, it's the right one for the mix. -/
theorem mix_nonzero {X : Nat} {b : Bool} (h : nonzero (ones n) X = some b) : (mix 32 S X != 0) = b := by
  rcases nonzero_spec h with ⟨rfl, rfl⟩ | ⟨rfl, k, hk, hf⟩
  · rw [mix_zero]; rfl
  · have h1 := mix_flag hS hk hf
    exact bne_iff_ne.mpr fun h0 => by rw [h0] at h1; simp at h1

/-- Writing pins in every lane writes them in the mix. -/
theorem mix_writePins (base : BitVec 5) (count v p : Nat) :
    mix 32 S (Lanes.writePins (ones n) base count v p) = Corollary.writePins base count (mix 32 S v) (mix 32 S p) :=
  hS.map₂ (affine_writePins base count) fun _ ha => get_writePins ha base count v p

/-- Writing the pins of `out` in every lane writes them in the mix. -/
theorem mix_writeOutPins (cfg : SMConfig) (v p : Nat) :
    mix 32 S (Lanes.writeOutPins (ones n) cfg v p) = Corollary.writeOutPins cfg (mix 32 S v) (mix 32 S p) := mix_writePins hS _ _ _ _

/-- Writing the pins of `set` in every lane writes them in the mix. -/
theorem mix_writeSetPins (cfg : SMConfig) (v p : Nat) :
    mix 32 S (Lanes.writeSetPins (ones n) cfg v p) = Corollary.writeSetPins cfg (mix 32 S v) (mix 32 S p) := mix_writePins hS _ _ _ _

/-- What `shiftIn` does in every lane, it does to the mix. -/
theorem mix_shiftIn (right : Bool) (isr : Nat) {k : Nat} (hk : k ≤ 32) (v : Nat) :
    mix 32 S (Lanes.shiftIn (ones n) right isr k v) = Corollary.shiftIn right (mix 32 S isr) k (mix 32 S v) :=
  hS.map₂ (affine_shiftIn right hk) fun _ ha => get_shiftIn ha right isr hk v

/-- What `shiftOut` gives in every lane mixes to what it gives for the mix. This is about its first
part, the bits that come out. -/
theorem mix_shiftOut_fst (right : Bool) (osr : Nat) {k : Nat} (hk : k ≤ 32) :
    mix 32 S (Lanes.shiftOut (ones n) right osr k).1 = (Corollary.shiftOut right (mix 32 S osr) k).1 :=
  hS.map (affine_shiftOut_fst right k) fun _ ha => congrArg Prod.fst (get_shiftOut ha right osr hk)

/-- What `shiftOut` gives in every lane mixes to what it gives for the mix. This is about its second
part, the register after the shift. -/
theorem mix_shiftOut_snd (right : Bool) (osr : Nat) {k : Nat} (hk : k ≤ 32) :
    mix 32 S (Lanes.shiftOut (ones n) right osr k).2 = (Corollary.shiftOut right (mix 32 S osr) k).2 :=
  hS.map (affine_shiftOut_snd right k) fun _ ha => congrArg Prod.snd (get_shiftOut ha right osr hk)

/-- What a shift does to the CRC register in every lane, it does to the mix. -/
theorem mix_crcFeed (cfg : SMConfig) (en : Bool) (k v crc : Nat) :
    mix 32 S (Lanes.crcFeed (ones n) cfg en k v crc) = Corollary.crcFeed cfg en k ((mix 32 S v).getLsbD 0) (mix 32 S crc) :=
  hS.map₂ (affine_crcFeed cfg en k) fun _ ha => get_crcFeed ha cfg en k v crc

/-- `jmp` in the lanes is `jmp` on their mix, if every lane answers its question the same way. -/
theorem execJmp_mix (cfg : SMConfig) (view : Nat) (sh : Pins) (s : Mach) (cond : JmpCond) (addr : BitVec 5) {b : Bool} {w : Word}
    (h : answer (ones n) cfg view s (.jmp cond addr) = some (b, w)) (im : BitVec 5 → BitVec 16) :
    (Lanes.execJmp (ones n) cfg sh s cond addr b).mix S =
      Corollary.execJmp cfg ⟨mix 32 S view, im⟩ (sh.mix S) (s.mix S) cond addr := by
  have hd : ∀ {X : Nat} {v : Word}, same (ones n) X = some v → mix 32 S X = v ∧ mix 32 S (dec (ones n) X) = v - 1 := fun {X v} hv =>
    ⟨hS.const (same_spec hv), hS.const fun a ha => by rw [get_dec ha, same_spec hv a ha]⟩
  cases cond with
  | always => rfl
  | notOsre => rfl
  | notX | notY =>
      simp only [answer, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, _⟩ := h
      obtain rfl := mix_nonzero hS hv
      simp [Lanes.execJmp, Corollary.execJmp, Res.mix, Mach.mix]
      split <;> simp_all
  | decX | decY =>
      simp only [answer, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, _⟩ := h
      obtain ⟨h1, h2⟩ := hd hv
      by_cases h0 : v = 0#32 <;> simp [Lanes.execJmp, Corollary.execJmp, Res.mix, Mach.mix, h1, h2, h0]
  | xNeY =>
      simp only [answer, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, _⟩ := h
      have h1 := mix_nonzero hS hv
      rw [mix_xor] at h1
      have h2 : (mix 32 S s.x != mix 32 S s.y) = v := by
        rw [← h1, Bool.eq_iff_iff]; simp [BitVec.xor_eq_zero_iff]
      simp only [Lanes.execJmp, Corollary.execJmp, Res.mix, Mach.mix, h2]
  | pin =>
      simp only [answer, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨c, hv, rfl, _⟩ := h
      have h1 : readPin (mix 32 S view) cfg.exec.jmpPin.toNat = c := mix_flag hS (Nat.mod_lt _ (by decide)) (sameFlag_spec hv)
      simp only [Lanes.execJmp, Corollary.execJmp, Res.mix, h1]

/-- `wait` in the lanes is `wait` on their mix, if every lane answers its question the same way. -/
theorem execWait_mix (cfg : SMConfig) (smId : Nat) (view : Nat) (sh : Pins) (s : Mach) (pol : Bool) (src : WaitSrc) (idx : BitVec 5)
    {b : Bool} {w : Word} (h : answer (ones n) cfg view s (.wait pol src idx) = some (b, w)) (im : BitVec 5 → BitVec 16) :
    (Lanes.execWait smId sh s pol src idx b).mix S =
      Corollary.execWait cfg smId ⟨mix 32 S view, im⟩ (sh.mix S) (s.mix S) pol src idx := by
  cases src with
  | gpio | pin =>
      simp only [answer, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨c, hv, rfl, _⟩ := h
      have h1 := mix_flag hS (Nat.mod_lt _ (by decide)) (sameFlag_spec hv)
      simp only [Lanes.execWait, Corollary.execWait, Res.mix, readPin, h1]
  | irq =>
      have e : (sh.mix S).irq = sh.irq := rfl
      simp only [Lanes.execWait, Corollary.execWait, e]
      split
      · rfl
      · split <;> rfl
  | reserved3 => rfl

/-- The source of an `in` in the lanes is the source on their mix. -/
theorem inSource_mix (cfg : SMConfig) (view : Nat) (s : Mach) (src : InSrc) (im : BitVec 5 → BitVec 16) :
    mix 32 S (Lanes.inSource (ones n) cfg view s src) = Corollary.inSource cfg ⟨mix 32 S view, im⟩ (s.mix S) src := by
  cases src <;> first | rfl | exact mix_zero 32 S |
    exact hS.map (affine_rotateRight cfg.pins.inBase.toNat) fun _ ha => get_rotr ha view cfg.pins.inBase.isLt

/-- `in` in the lanes is `in` on their mix. -/
theorem execIn_mix (cfg : SMConfig) (view : Nat) (sh : Pins) (s : Mach) (src : InSrc) (count : BitVec 5) (im : BitVec 5 → BitVec 16) :
    (Lanes.execIn (ones n) cfg view sh s src count).mix S =
      Corollary.execIn cfg ⟨mix 32 S view, im⟩ (sh.mix S) (s.mix S) src count := by
  have hv := inSource_mix hS cfg view s src im
  have hi := mix_shiftIn hS cfg.shift.inShiftRight s.isr (bitCount_le count) (Lanes.inSource (ones n) cfg view s src)
  have hc := mix_crcFeed hS cfg cfg.shift.crcIn (bitCount count) (Lanes.inSource (ones n) cfg view s src) s.crc
  rw [hv] at hi hc
  simp only [Lanes.execIn, Corollary.execIn, Fifo.isFull, Mach.mix, List.length_map]
  simp only [Mach.mix] at hi hc
  split
  · by_cases hf : s.rx.length ≥ fifoDepth
    · simp [hf, Res.mix, Mach.mix]
    · simp [hf, Res.mix, Mach.mix, Fifo.push, hi, hc]
  · simp [Res.mix, Mach.mix, hi, hc]

/-- `out` in the lanes is `out` on their mix, if every lane answers its question the same way. -/
theorem execOut_mix (cfg : SMConfig) (view : Nat) (sh : Pins) (s : Mach) (dst : OutDst) (count : BitVec 5) {b : Bool} {w : Word}
    (h : answer (ones n) cfg view s (.out dst count) = some (b, w)) :
    (Lanes.execOut (ones n) cfg sh s dst count w).mix S = Corollary.execOut cfg (sh.mix S) (s.mix S) dst count := by
  have hv : mix 32 S (outWord (ones n) cfg s count) = (Corollary.shiftOut cfg.shift.outShiftRight (mix 32 S s.osr) (bitCount count)).1 :=
    mix_shiftOut_fst hS cfg.shift.outShiftRight s.osr (bitCount_le count)
  have ho := mix_shiftOut_snd hS cfg.shift.outShiftRight s.osr (bitCount_le count)
  have hc := mix_crcFeed hS cfg cfg.shift.crcOut (bitCount count) (outWord (ones n) cfg s count) s.crc
  rw [hv] at hc
  by_cases hs : cfg.shift.autopull ∧ s.osrCnt ≥ thresh cfg.shift.pullThresh
  · have hs' : cfg.shift.autopull ∧ (s.mix S).osrCnt ≥ thresh cfg.shift.pullThresh := hs
    simp only [Lanes.execOut, Corollary.execOut, hs, hs']
    rfl
  · have hs' : ¬ (cfg.shift.autopull ∧ (s.mix S).osrCnt ≥ thresh cfg.shift.pullThresh) := hs
    simp only [Lanes.execOut, Corollary.execOut, hs, hs', ite_false]
    cases dst with
    | pc | exec =>
        simp only [answer, hs, ite_false, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨c, hw, _, rfl⟩ := h
        have e := hv.symm.trans (hS.const (same_spec hw))
        simp only [Res.mix, Mach.mix, Pins.mix, ho, hc, e]
    | _ => simp only [Res.mix, Mach.mix, Pins.mix, hv, ho, hc, mix_writeOutPins hS]

omit hS in
/-- `push` in the lanes is `push` on their mix. -/
theorem execPush_mix (cfg : SMConfig) (sh : Pins) (s : Mach) (ifFull block : Bool) :
    (Lanes.execPush cfg sh s ifFull block).mix S = Corollary.execPush cfg (sh.mix S) (s.mix S) ifFull block := by
  have h1 : (s.mix S).isrCnt = s.isrCnt := rfl
  have h2 : (s.mix S).rx.isFull = decide (s.rx.length ≥ fifoDepth) := by simp [Fifo.isFull, Mach.mix]
  simp only [Lanes.execPush, Corollary.execPush, h1, h2, decide_eq_true_eq]
  split
  · rfl
  · split
    · cases block <;> simp [Res.mix, Mach.mix]
    · simp [Res.mix, Mach.mix, Fifo.push]

omit hS in
/-- The first word of a FIFO in the lanes mixes to the first word of the mixed FIFO. -/
theorem headD_mix (l : List Nat) : mix 32 S (l.headD 0) = (l.map (mix 32 S)).headD 0 := by
  cases l <;> simp

omit hS in
/-- `pull` in the lanes is `pull` on their mix. -/
theorem execPull_mix (cfg : SMConfig) (sh : Pins) (s : Mach) (ifEmpty block : Bool) :
    (Lanes.execPull cfg sh s ifEmpty block).mix S = Corollary.execPull cfg (sh.mix S) (s.mix S) ifEmpty block := by
  have h1 : (s.mix S).osrCnt = s.osrCnt := rfl
  have h2 : (s.mix S).tx.isEmpty = s.tx.isEmpty := by simp [Fifo.isEmpty, Mach.mix]
  simp only [Lanes.execPull, Corollary.execPull, h1, h2]
  split
  · rfl
  · split
    · cases block <;> simp [Res.mix, Mach.mix]
    · simp only [Res.mix, Mach.mix, Fifo.peek, Fifo.drop, headD_mix, List.map_tail]

/-- The source of a `mov` in the lanes is the source on their mix. -/
theorem movSource_mix (cfg : SMConfig) (view : Nat) (s : Mach) (src : MovSrc) (im : BitVec 5 → BitVec 16) :
    mix 32 S (Lanes.movSource (ones n) cfg view s src) = Corollary.movSource cfg ⟨mix 32 S view, im⟩ (s.mix S) src := by
  cases src with
  | pins => exact hS.map (affine_rotateRight cfg.pins.inBase.toNat) fun _ ha => get_rotr ha view cfg.pins.inBase.isLt
  | null => exact mix_zero 32 S
  | status =>
      simp only [Lanes.movSource, Corollary.movSource, Lanes.statusValue, Corollary.statusValue, Fifo.level, Mach.mix, List.length_map]
      cases cfg.exec.statusSel <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        split <;> first | exact mix_rep hS (by decide : 32 ≤ 64) _ | exact mix_zero 32 S
  | _ => rfl

/-- What a `mov` does to a word on the way, it does to the mix: nothing, inverting it, or reversing
its bits. -/
theorem movApply_mix (op : MovOp) (v : Nat) : mix 32 S (Lanes.movApply (ones n) op v) = Corollary.movApply op (mix 32 S v) :=
  hS.map (affine_movApply op) fun _ ha => movApply_at ha op v

/-- `mov` in the lanes is `mov` on their mix, if every lane answers its question the same way. -/
theorem execMov_mix (cfg : SMConfig) (view : Nat) (sh : Pins) (s : Mach) (dst : MovDst) (op : MovOp) (src : MovSrc) {b : Bool} {w : Word}
    (h : answer (ones n) cfg view s (.mov dst op src) = some (b, w)) (im : BitVec 5 → BitVec 16) :
    (Lanes.execMov (ones n) cfg view sh s dst op src w).mix S =
      Corollary.execMov cfg ⟨mix 32 S view, im⟩ (sh.mix S) (s.mix S) dst op src := by
  have hv : mix 32 S (Lanes.movApply (ones n) op (Lanes.movSource (ones n) cfg view s src)) =
      Corollary.movApply op (Corollary.movSource cfg ⟨mix 32 S view, im⟩ (s.mix S) src) := by
    rw [movApply_mix hS, movSource_mix hS]
  cases dst with
  | pc | exec =>
      simp only [answer, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨c, hw, _, rfl⟩ := h
      have e := hv.symm.trans (hS.const (same_spec hw))
      simp only [Lanes.execMov, Corollary.execMov, e]
      rfl
  | _ =>
      simp only [Lanes.execMov, Corollary.execMov, ← hv]
      simp only [Res.mix, Mach.mix, Pins.mix, mix_writeOutPins hS]

omit hS in
/-- `irq` in the lanes is `irq` on their mix. -/
theorem execIrq_mix (smId : Nat) (sh : Pins) (s : Mach) (clear wait : Bool) (idx : BitVec 5) :
    (Lanes.execIrq smId sh s clear wait idx).mix S = Corollary.execIrq smId (sh.mix S) (s.mix S) clear wait idx := by
  have h1 : (s.mix S).irqSetDone = s.irqSetDone := rfl
  have h2 : (sh.mix S).irq = sh.irq := rfl
  simp only [Lanes.execIrq, Corollary.execIrq, h1, h2]
  split
  · rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

/-- `set` in the lanes is `set` on their mix. -/
theorem execSet_mix (cfg : SMConfig) (sh : Pins) (s : Mach) (dst : SetDst) (data : BitVec 5) :
    (Lanes.execSet (ones n) cfg sh s dst data).mix S = Corollary.execSet cfg (sh.mix S) (s.mix S) dst data := by
  have hv := mix_rep hS (by decide : 32 ≤ 64) (data.setWidth 32)
  cases dst <;> simp only [Lanes.execSet, Corollary.execSet, Res.mix, Mach.mix, Pins.mix, mix_writeSetPins hS, hv]

/-- **One operation.** When every lane answers its question the same way, what the operation does in
the lanes it does to their mix. -/
theorem execOp_mix (cfg : SMConfig) (smId : Nat) (view : Nat) (sh : Pins) (s : Mach) (op : Op) {b : Bool} {w : Word}
    (h : answer (ones n) cfg view s op = some (b, w)) (im : BitVec 5 → BitVec 16) :
    (Lanes.execOp (ones n) cfg smId view sh s b w op).mix S =
      Corollary.execOp cfg smId ⟨mix 32 S view, im⟩ (sh.mix S) (s.mix S) op := by
  cases op with
  | jmp cond addr => exact execJmp_mix hS cfg view sh s cond addr h im
  | wait pol src idx => exact execWait_mix hS cfg smId view sh s pol src idx h im
  | in_ src count => exact execIn_mix hS cfg view sh s src count im
  | out dst count => exact execOut_mix hS cfg view sh s dst count h
  | push f bl _ => exact execPush_mix cfg sh s f bl
  | pull e bl _ => exact execPull_mix cfg sh s e bl
  | mov dst op src => exact execMov_mix hS cfg view sh s dst op src h im
  | irq _ c w idx => exact execIrq_mix smId sh s c w idx
  | set dst data => exact execSet_mix hS cfg sh s dst data

/-- The side-set in the lanes is the side-set on their mix. -/
theorem applySideSet_mix (cfg : SMConfig) (split : DsSplit) (sh : Pins) :
    (Lanes.applySideSet (ones n) cfg split sh).mix S = Corollary.applySideSet cfg split (sh.mix S) := by
  have hv := mix_rep hS (by decide : 32 ≤ 64) (split.sideData.setWidth 32)
  simp only [Lanes.applySideSet, Corollary.applySideSet]
  split
  · split <;> simp only [Pins.mix, mix_writePins hS, hv]
  · rfl

omit hS in
/-- Autopull in the lanes is autopull on their mix. -/
theorem refill_mix (cfg : SMConfig) (s : Mach) : (refill cfg s).mix S = autopullRefill cfg (s.mix S) := by
  have h1 : (s.mix S).osrCnt = s.osrCnt := rfl
  have h2 : (s.mix S).tx.isEmpty = s.tx.isEmpty := by simp [Fifo.isEmpty, Mach.mix]
  simp only [refill, autopullRefill, h1, h2]
  split
  · simp only [Mach.mix, Fifo.peek, Fifo.drop, headD_mix, List.map_tail]
  · rfl

end Correct

/-! ## One execution cycle -/

/-- The answer to the question `Lanes.tick` asks, if every lane is steered the same way. -/
def answerTick (u : Nat) (cfg : SMConfig) (view : Nat) (fetch : BitVec 5 → Instr) (s : Mach) : Option (Bool × Word) :=
  if s.delay > 0 ∧ ¬ s.hostExec then some (false, 0)
  else
    let i := match s.execPending with | some w => decode w | none => fetch s.pc
    let isPull := match i.op with | .pull .. => true | _ => false
    answer u cfg view (if isPull then s else refill cfg s) i.op

/-- **Superposition, one execution cycle.** When every lane is steered the same way, the packed
cycle, which is `SM.tick` in every lane (`Lanes.tick_at`), is `SM.tick` on the mix of any odd number
of lanes too: for every program, configuration and state. -/
theorem tick_mix {n : Nat} {S : List Nat} (hS : Odd n S) (cfg : SMConfig) (smId : Nat) (view : Nat) (im : BitVec 5 → BitVec 16)
    (sh : Pins) (s : Mach) {b : Bool} {w : Word}
    (h : answerTick (ones n) cfg view (fun p => decode (im p)) s = some (b, w)) :
    let r := (Lanes.tick (ones n) cfg smId view (fun p => decode (im p)) sh s).2 b w
    (r.1.mix S, r.2.mix S) = SM.tick cfg smId ⟨mix 32 S view, im⟩ (sh.mix S) (s.mix S) := by
  have e1 : (s.mix S).delay = s.delay := rfl
  have e2 : (s.mix S).hostExec = s.hostExec := rfl
  by_cases hd : s.delay > 0 ∧ ¬ s.hostExec
  · simp only [Lanes.tick, SM.tick, e1, e2, hd]
    rfl
  · have e3 : (s.mix S).execPending = s.execPending := rfl
    rcases hp : s.execPending with _ | word
    case' none =>
      have hw : (s.mix S).currentWord ⟨mix 32 S view, im⟩ = im s.pc := by simp only [SMState.currentWord, e3, hp]; rfl
      simp only [answerTick, Lanes.tick, SM.tick, e1, e2, hd, ite_false, hw, hp] at h ⊢
      generalize decode (im s.pc) = i at h ⊢
    case' some =>
      have hw : (s.mix S).currentWord ⟨mix 32 S view, im⟩ = word := by simp only [SMState.currentWord, e3, hp]
      simp only [answerTick, Lanes.tick, SM.tick, e1, e2, hd, ite_false, hw, hp] at h ⊢
      generalize decode word = i at h ⊢
    all_goals
      have hs : ∀ c : Bool, (if c = true then s else refill cfg s).mix S =
          if c = true then s.mix S else autopullRefill cfg (s.mix S) := by
        intro c; cases c <;> simp [refill_mix]
      rw [← hs]
      generalize (if (match i.op with | .pull .. => true | _ => false) = true then s
        else refill cfg s) = s' at h ⊢
      rw [← execOp_mix hS cfg smId view sh s' i.op h im]
      generalize Lanes.execOp (ones n) cfg smId view sh s' b w i.op = r
      have e4 : (r.mix S).sh = r.sh.mix S := rfl
      have e5 : (r.mix S).stalled = r.stalled := rfl
      simp only [e4, e5, ← applySideSet_mix hS]
      split
      · rfl
      · rfl

end Wave
