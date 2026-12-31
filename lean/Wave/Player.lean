import Wave.Gapless
import Corollary.Programs

/-!
# Playing arbitrary waveforms

The other programs of the library are for one protocol each. The two in this file are for all of
them, as far as the chip only sends. The host works out the levels, and the program puts the bits of
its words on the pins, one after the other and without a gap, for as long as the host goes on.

* `plays_fed`: if a program passes the check for one word (`frame`), the pins have the bits of all
  words that the host sends, in order, for every host that keeps up (`KeepsUp`).
* `every_waveform_fed`: every waveform on GPIO 1 with its edges on a grid of 11 clocks is what the
  chip does for the words `wordsOf`, however long it is. The host may queue up to four words before
  it switches the machine on. From then on it only has to see to it that the TX FIFO, with its four
  places, neither overflows nor runs dry.
* `every_waveform_eight_fed`: the same for GPIO 0 to 7 at once, on a grid of 88 clocks.
* `plays`, `every_waveform` and `every_waveform_eight`: the same three for the host that sends a
  word exactly every 352 clocks.

The theorems start at reset, at the RTL pins. They have no premise about the waveform,
and none about the host except what it sends and when. The number of words is free, so the runs can
have any length, and still the kernel evaluates only one frame of each program
(`Drawing.fed_on_pins`).
-/

namespace Wave.Player

open Corollary Corollary.Asm Corollary.Lanes Corollary.Proofs Corollary.Programs Rtl Rtl.Chip

set_option maxRecDepth 100000

/-! ## Words as levels -/

/-- One word on the `w` pins from `p` on. It has `n` steps of `w` bits each, bit 0 first, and a step
takes `L` cycles of `D` clocks. Before them, for one cycle less than a step and one clock more, the
pins may have any level: there they still have the last step of the word before. -/
def frame (D L p w n : Nat) : Drawing :=
  { unit := D, lead := 1, width := L - 1 + L * n
    lines := (List.range w).map fun q => ⟨p + q, .drives, List.replicate (L - 1) .free ++ (List.range (L * n)).map fun x => .bit (w * (x / L) + q) false⟩ }

/-- Column `c + 1` of `frame` begins in clock `D * (c + 1) + 1`, because the first column lasts one
clock longer. -/
theorem frame_start (D L p w n c : Nat) : (frame D L p w n).start (fun _ => 0) (c + 1) = D * (c + 1) + 1 := by
  induction c with
  | zero =>
      show 0 + ((if 0 = 0 then 1 else 0) + D + if 0 ∈ ([] : List Nat) then 0 else 0) = _
      simp only [ite_true, List.not_mem_nil, ite_false]
      omega
  | succ c ih =>
      show (frame D L p w n).start (fun _ => 0) (c + 1) + ((if c + 1 = 0 then 1 else 0) + D + if c + 1 ∈ ([] : List Nat) then 0 else 0) = _
      rw [ih, Nat.mul_succ D (c + 1)]
      simp only [Nat.succ_ne_zero, List.not_mem_nil, ite_false]
      omega

/-- In step `k` pin `p + q` has bit `w * k + q`. -/
theorem frame_shown {D L p w n x q : Nat} {β : Nat → Bool} {o : ChipOut} (h : (frame D L p w n).Shown β (L - 1 + x) o) (hq : q < w) (hx : x < L * n) :
    pinDrive (p + q) o = some (β (w * (x / L) + q)) := by
  have h1 := h _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩) (by simp)
  have e : (List.replicate (L - 1) Cell.free ++ (List.range (L * n)).map fun x => Cell.bit (w * (x / L) + q) false).getD (L - 1 + x) .free =
      .bit (w * (x / L) + q) false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_add_right _ _), List.length_replicate, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_range hx]
    rfl
  simp only [Line.cell, e, Cell.Shown, Bool.xor_false] at h1
  exact h1

/-- Bit `i` of the word is bit `i` of the payload. -/
def bits : Nat → Level := fun i => .bit i false

/-- The word for the bits of `v` is `v`. -/
theorem wordOf_bits (v : Word) : wordOf (fun i => v.getLsbD i) 32 bits = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_wordOf _ _ hi]
  simp [bits, Level.at]

/-! ## The theorem for such a program -/

/-- The clock, counted from the switch on, in which the first step of the first word is on the pins,
when that word is there from clock `a` on. -/
def firstAt (D L a : Nat) : Nat := looks D 0 a + D * (L - 1) + 1

/-- The clock, counted from the switch on, in which the first step of the first word is on the pins
when the host is `feed`. Its first word is there from clock 326 on. -/
def first (D L : Nat) : Nat := looks D 0 326 + D * (L - 1) + 1

/-- **The pins have the bits of the host's words, for every host that keeps up.** The program `fw`
passes the check for one word (`h`), it puts nothing into the RX FIFO (`hq`), and its flags are
clear when it is loaded. From reset, the host loads it over the SPI pins into machine 0, queues the
words `q`, switches the machine on, and then does `xs`: it sends the rest of the words `vs`. The
first one is there from clock `a` on, none is late, and none comes before there is room for it
(`KeepsUp`). All input pins are high. Then step `k` of word `i` is on the pins for the `D * L`
clocks from `firstAt D L a + D * L * (n * i + k)` on, one step right after the other, for any number
of words and whenever they came. -/
theorem plays_fed {D L p w n : Nat} {fw : Firmware} {G : List (List Nat)} (hb : Boots (loadW 0 fw) (loaded 0 fw))
    (hD : ((switched (loaded 0 fw) 1).cfg (0 : Fin 3)).div = D) (h : (frame D L p w n).again 32 (switched (loaded 0 fw) 1) 0 G (D * (L * n)) bits [] = true)
    (hq : ((List.range 32).all fun a => mute ((switched (loaded 0 fw) 1).cfg (0 : Fin 3)) (decode ((switched (loaded 0 fw) 1).imemFn (BitVec.ofNat 5 a))).op) = true)
    (hc : Clean ((switched (loaded 0 fw) 1).sm (0 : Fin 3))) (hL : 2 ≤ L) (hp : pullClocks (switched (loaded 0 fw) 1) 0 = D * (L - 1))
    {vs : List Word} {a : Nat} {q : List Word} {xs : List SpiAct} (k : KeepsUp 0 D (D * (L * n)) (D * L) vs a q xs) :
    let out := outIn (loopF ((bootThen (loadW 0 fw ++ txW 0 q) 1 xs).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ i v, vs[i]? = some v → ∀ k b j, k < n → b < w → j < D * L →
      pinDrive (p + b) (out (onClock (loadW 0 fw) q.length + (firstAt D L a + D * L * (n * i + k) + j))) = some (v.getLsbD (w * k + b)) := by
  have lasts := k.lasts
  intro out i v hv k b j hk hb' hj
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, Nat.zero_mul] at hj; exact absurd hj (Nat.not_lt_zero j)
    · exact h0
  have words : (vs.map fun v i => v.getLsbD i).map (fun β => wordOf β 32 bits) = vs := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id vs]
    exact List.map_congr_left fun v _ => wordOf_bits v
  have key := Drawing.fed_on_pins hb hD h hq hc (Nat.dvd_mul_right D (L * n)) (βs := vs.map fun v i => v.getLsbD i) (by rw [words]; assumption) (.inr (by decide)) (s := []) rfl
    fun i β _ c t _ _ => ⟨fun l hl hs => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hl
      exact absurd hs (by simp), fun p hp _ => (by decide : ∀ p, p < 20 → (BitVec.allOnes 20).getLsbD p = true) p hp⟩
  have hi := (List.getElem?_eq_some_iff.mp hv).1
  -- the column of this clock
  have hx : L * k + j / D < L * n := by
    have h1 : j / D < L := Nat.div_lt_of_lt_mul hj
    have h2 : L * (k + 1) ≤ L * n := Nat.mul_le_mul_left L hk
    rw [Nat.mul_succ] at h2
    omega
  have hk' : (L * k + j / D) / L = k := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul hj), Nat.add_zero]
  obtain ⟨M, hM⟩ : ∃ M, L = M + 2 := ⟨L - 2, by omega⟩
  have at' : (frame D L p w n).At (fun _ => 0) (L - 1 + (L * k + j / D)) (D * (L - 1) + 1 + (D * L * k + j)) := by
    have h1 := Nat.div_add_mod j D
    have h2 := Nat.mod_lt j hD0
    have e : L - 1 + (L * k + j / D) = (M + (L * k + j / D)) + 1 := by omega
    have e1 : D * (M + (L * k + j / D) + 1) = D * (L - 1) + D * L * k + D * (j / D) := by
      rw [show M + (L * k + j / D) + 1 = (L - 1) + L * k + j / D by omega, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
    refine ⟨Nat.add_lt_add_left hx _, ?_, ?_⟩
    · rw [e, frame_start, e1]; omega
    · rw [e, frame_start, Nat.mul_succ, e1]; omega
  have ht : D * (L - 1) + 1 + (D * L * k + j) ≤ D * (L * n) + pullClocks (switched (loaded 0 fw) 1) 0 := by
    have h2 : D * L * (k + 1) ≤ D * L * n := Nat.mul_le_mul_left _ hk
    rw [Nat.mul_succ] at h2
    rw [hp, ← Nat.mul_assoc]
    omega
  have hN : looks D 0 a + D * (L * n) * i + (D * (L - 1) + 1 + (D * L * k + j)) < 3 + lasting xs := by
    have h2 : D * L * (k + 1) ≤ D * L * n := Nat.mul_le_mul_left _ hk
    have h3 : D * (L * n) * (i + 1) ≤ D * (L * n) * vs.length := Nat.mul_le_mul_left _ hi
    have h5 : D * (L - 1) + D = D * L := by rw [show L = L - 1 + 1 by omega, Nat.mul_succ, Nat.add_sub_cancel]
    rw [Nat.mul_succ] at h2 h3
    rw [← Nat.mul_assoc D L n] at h3 lasts ⊢
    omega
  have shown := key i (fun b => v.getLsbD b) (by rw [List.getElem?_map, hv]; rfl) _ _ at' ht hN
  have e : onClock (loadW 0 fw) q.length + (firstAt D L a + D * L * (n * i + k) + j) =
      onClock (loadW 0 fw) q.length + (looks D 0 a + D * (L * n) * i + (D * (L - 1) + 1 + (D * L * k + j))) := by
    rw [firstAt, Nat.mul_add (D * L), ← Nat.mul_assoc (D * L), Nat.mul_assoc D L n]
    omega
  have bit := frame_shown shown hb' hx
  rw [hk'] at bit
  show pinDrive (p + b) (outIn _ _) = _
  rw [e]
  exact bit

/-- **The pins have the bits of the host's words.** As `plays_fed`, for the host that sends the
words `vs`, one every `D * (L * n)` clocks, and rests. Then step `k` of word `i` is on the pins for
the `D * L` clocks from `first D L + D * L * (n * i + k)` on, one step right after the other, for
any number of words. -/
theorem plays {D L p w n : Nat} {fw : Firmware} {G : List (List Nat)} (hb : Boots (loadW 0 fw) (loaded 0 fw))
    (hD : ((switched (loaded 0 fw) 1).cfg (0 : Fin 3)).div = D) (h : (frame D L p w n).again 32 (switched (loaded 0 fw) 1) 0 G (D * (L * n)) bits [] = true)
    (hq : ((List.range 32).all fun a => mute ((switched (loaded 0 fw) 1).cfg (0 : Fin 3)) (decode ((switched (loaded 0 fw) 1).imemFn (BitVec.ofNat 5 a))).op) = true)
    (hc : Clean ((switched (loaded 0 fw) 1).sm (0 : Fin 3))) (hL : 2 ≤ L) (hT : 326 ≤ D * (L * n)) (hp : pullClocks (switched (loaded 0 fw) 1) 0 = D * (L - 1)) {r : Nat} (hr : 326 + D + D * L ≤ r) (vs : List Word) :
    let out := outIn (loopF ((bootThen (loadW 0 fw) 1 (feed 0 (D * (L * n)) vs r)).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ i v, vs[i]? = some v → ∀ k q j, k < n → q < w → j < D * L →
      pinDrive (p + q) (out (onClock (loadW 0 fw) 0 + (first D L + D * L * (n * i + k) + j))) = some (v.getLsbD (w * k + q)) := by
  have h0 := (Drawing.again_spec h).waits.div
  have key := plays_fed hb hD h hq hc hL hp (feed_keepsUp (hD ▸ h0) (Nat.le_of_dvd (by omega) (Nat.dvd_mul_right D (L * n))) hT hr vs)
  rw [show loadW 0 fw ++ txW 0 [] = loadW 0 fw from List.append_nil _] at key
  exact key

/-- The words for a waveform on `w` pins, `n` steps to a word and the first of them in its lowest
bits. `levels s q` is the level of pin `q` in step `s`. -/
def wordsOf (w n : Nat) (levels : Nat → Nat → Bool) (N : Nat) : List Word := (List.range N).map fun i => wordOf (fun b => levels (n * i + b / w) (b % w)) 32 bits

/-- `wordsOf` gives `N` words. -/
theorem length_wordsOf (w n : Nat) (levels : Nat → Nat → Bool) (N : Nat) : (wordsOf w n levels N).length = N := by simp [wordsOf]

/-- Every level has its bit in the words of `wordsOf`, if the `n` steps of a word use all its 32
bits. -/
theorem wordsOf_bit {w n N : Nat} {levels : Nat → Nat → Bool} (hw : w * n = 32) {s q : Nat} (hs : s < n * N) (hq : q < w) :
    s % n < n ∧ ∃ v, (wordsOf w n levels N)[s / n]? = some v ∧ v.getLsbD (w * (s % n) + q) = levels s q := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.zero_mul] at hs; exact absurd hs (Nat.not_lt_zero s)
    · exact h0
  have hk : s % n < n := Nat.mod_lt s hn
  refine ⟨hk, _, by rw [wordsOf, List.getElem?_map, List.getElem?_range (Nat.div_lt_of_lt_mul hs)]; rfl, ?_⟩
  have hb : w * (s % n) + q < 32 := by
    have h2 : w * (s % n + 1) ≤ w * n := Nat.mul_le_mul_left w hk
    rw [Nat.mul_succ, hw] at h2
    omega
  rw [getLsbD_wordOf _ _ hb]
  simp only [bits, Level.at, Bool.xor_false]
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq, Nat.add_zero, Nat.div_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

/-- A program whose pins have the bits of any words that the host sends (`h`) can play every
waveform. For some words, `levels s q` is the level of pin `p + q` in step `s`. The `n` steps of a
word use all its 32 bits. -/
theorem plays_every {D L p w n : Nat} {fw : Firmware} {r : Nat} (hw : w * n = 32)
    (h : ∀ vs : List Word, let out := outIn (loopF ((bootThen (loadW 0 fw) 1 (feed 0 (D * (L * n)) vs r)).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
      ∀ i v, vs[i]? = some v → ∀ k q j, k < n → q < w → j < D * L →
        pinDrive (p + q) (out (onClock (loadW 0 fw) 0 + (first D L + D * L * (n * i + k) + j))) = some (v.getLsbD (w * k + q))) (levels : Nat → Nat → Bool) (N : Nat) :
    ∃ vs : List Word, vs.length = N ∧
      let out := outIn (loopF ((bootThen (loadW 0 fw) 1 (feed 0 (D * (L * n)) vs r)).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
      ∀ s q j, s < n * N → q < w → j < D * L → pinDrive (p + q) (out (onClock (loadW 0 fw) 0 + (first D L + D * L * s + j))) = some (levels s q) := by
  refine ⟨wordsOf w n levels N, length_wordsOf w n levels N, fun s q j hs hq hj => ?_⟩
  obtain ⟨hk, v, h1, h2⟩ := wordsOf_bit (levels := levels) hw hs hq
  have h3 := h _ _ v h1 _ q j hk hq hj
  rwa [Nat.div_add_mod, h2] at h3

/-! ## One pin -/

/-- Take a word and put its 32 bits on GPIO 1, one every 11 clocks. The last bit goes out in the
clock before the next `pull`, so it is on the pin while the delay of that `pull` runs. -/
def one : Firmware :=
  { program :=
      { name := "player"
        lines :=
        [ { stmt := .pull false true, delay := 9 }
        , { stmt := .out .pins 1 }
        , { stmt := .set .x 29, delay := 9 }
        , { label := some "next", stmt := .out .pins 1, delay := 9 }
        , { stmt := .jmp .decX "next" }
        , { stmt := .out .pins 1 } ] }
    config := { clkdiv := 1, exec := { wrapTop := 5 }, pins := { outBase := 1, setBase := 1, outCount := 1, setCount := 1 } }
    init := [.set .pins 1, .set .pindirs 1] }

/-- The host's writes load `one`. -/
theorem one_loads : Boots (loadW 0 one) (loaded 0 one) := ⟨by decide +kernel, by decide +kernel⟩

/-- After 352 clocks the program is back at its `pull`. X has run out by then, and the pin has the
last bit. -/
theorem one_again : (frame 1 11 1 1 32).again 32 (switched (loaded 0 one) 1) 0 [List.range 32, [129]] 352 bits [] = true := by decide +kernel

/-- The host's words on GPIO 1, bit after bit, for every host that keeps up. -/
theorem one_fed {vs : List Word} {a : Nat} {q : List Word} {xs : List SpiAct} (k : KeepsUp 0 1 352 11 vs a q xs) :
    let out := outIn (loopF ((bootThen (loadW 0 one ++ txW 0 q) 1 xs).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ i v, vs[i]? = some v → ∀ k b j, k < 32 → b < 1 → j < 11 →
      pinDrive (1 + b) (out (onClock (loadW 0 one) q.length + (firstAt 1 11 a + 11 * (32 * i + k) + j))) = some (v.getLsbD (1 * k + b)) :=
  plays_fed (D := 1) (L := 11) (n := 32) one_loads (by decide +kernel) one_again (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide)
    (by decide +kernel) k

/-- **Every waveform on a pin, of any length, from every host that keeps up.** `w s` is the level in
step `s`, and the waveform has `32 * n` steps. From reset, the host loads the program `one` over the
SPI pins, queues the first words `q` of the waveform (`wordsOf`) if it likes, up to four, switches
the machine on, and then sends the others in any rhythm in which none is late and none comes before
there is room for it (`KeepsUp`). The first word is there from clock `a` after the switch on, which
is 0 if one was queued. Then GPIO 1 has the level `w s` for 11 clocks, from clock `a + 11 + 11 * s`
after the switch on, for every step. -/
theorem every_waveform_fed (w : Nat → Bool) (n : Nat) {a : Nat} {q : List Word} {xs : List SpiAct} (k : KeepsUp 0 1 352 11 (wordsOf 1 32 (fun s _ => w s) n) a q xs) :
    let out := outIn (loopF ((bootThen (loadW 0 one ++ txW 0 q) 1 xs).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ s j, s < 32 * n → j < 11 → pinDrive 1 (out (onClock (loadW 0 one) q.length + (a + 11 + 11 * s + j))) = some (w s) := by
  intro out s j hs hj
  obtain ⟨hk, v, h1, h2⟩ := wordsOf_bit (w := 1) (levels := fun s _ => w s) rfl hs Nat.one_pos
  have h3 := one_fed k _ v h1 _ 0 j hk Nat.one_pos hj
  rw [Nat.div_add_mod, h2, show firstAt 1 11 a = a + 11 by simp [firstAt, looks]] at h3
  exact h3

/-- The program `one` plays the host's words on GPIO 1, bit after bit from the lowest one on, 11
clocks for each. -/
theorem one_plays (vs : List Word) :
    let out := outIn (loopF ((bootThen (loadW 0 one) 1 (feed 0 352 vs 400)).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ i v, vs[i]? = some v → ∀ k q j, k < 32 → q < 1 → j < 11 →
      pinDrive (1 + q) (out (onClock (loadW 0 one) 0 + (first 1 11 + 11 * (32 * i + k) + j))) = some (v.getLsbD (1 * k + q)) := by
  have key := one_fed (feed_keepsUp (by decide) (by decide) (by decide) (by decide) vs (r := 400))
  rw [show loadW 0 one ++ txW 0 [] = loadW 0 one from List.append_nil _] at key
  exact key

/-- **Every waveform on a pin, of any length.** `w s` is the level in step `s`, and the waveform has
`32 * n` steps. There are `n` words for it. From reset, the host loads the program `one` over the
SPI pins, switches the machine on, and sends these words, one every 352 clocks (`feed`). Then GPIO 1
has the level `w s` for 11 clocks, from clock `337 + 11 * s` after the switch on, for every step. -/
theorem every_waveform (w : Nat → Bool) (n : Nat) : ∃ vs : List Word, vs.length = n ∧
    let out := outIn (loopF ((bootThen (loadW 0 one) 1 (feed 0 352 vs 400)).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ s j, s < 32 * n → j < 11 → pinDrive 1 (out (onClock (loadW 0 one) 0 + (337 + 11 * s + j))) = some (w s) := by
  obtain ⟨vs, h1, h2⟩ := plays_every (D := 1) (L := 11) (p := 1) (w := 1) (n := 32) (r := 400) rfl one_plays (fun s _ => w s) n
  exact ⟨vs, h1, fun s j hs hj => h2 s 0 j hs Nat.one_pos hj⟩

/-! ## Eight pins -/

/-- Take a word and put its four bytes on GPIO 0 to 7, one every 88 clocks. `set` reaches five pin
directions, so the start uses `out` for all eight, and leaves the OSR as a frame does. -/
def eight : Firmware :=
  { program :=
      { name := "player8"
        lines :=
        [ { stmt := .pull false true, delay := 9 }
        , { stmt := .out .pins 8, delay := 10 }
        , { stmt := .out .pins 8, delay := 10 }
        , { stmt := .out .pins 8, delay := 10 }
        , { stmt := .out .pins 8 } ] }
    config := { clkdiv := 8, exec := { wrapTop := 4 }, pins := { outBase := 0, outCount := 8 } }
    init := [.mov .osr .invert .null, .out .pindirs 8, .out .null 24] }

/-- The host's writes load `eight`. -/
theorem eight_loads : Boots (loadW 0 eight) (loaded 0 eight) := ⟨by decide +kernel, by decide +kernel⟩

/-- After 352 clocks the program is back at its `pull`, and the pins have the last byte. -/
theorem eight_again : (frame 8 11 0 8 4).again 32 (switched (loaded 0 eight) 1) 0 ((List.range 8).map fun q => [128 + q]) 352 bits [] = true := by decide +kernel

/-- The host's words on GPIO 0 to 7, byte after byte, for every host that keeps up. -/
theorem eight_fed {vs : List Word} {a : Nat} {q : List Word} {xs : List SpiAct} (k : KeepsUp 0 8 352 88 vs a q xs) :
    let out := outIn (loopF ((bootThen (loadW 0 eight ++ txW 0 q) 1 xs).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ i v, vs[i]? = some v → ∀ k b j, k < 4 → b < 8 → j < 88 →
      pinDrive (0 + b) (out (onClock (loadW 0 eight) q.length + (firstAt 8 11 a + 88 * (4 * i + k) + j))) = some (v.getLsbD (8 * k + b)) :=
  plays_fed (D := 8) (L := 11) (n := 4) eight_loads (by decide +kernel) eight_again (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide)
    (by decide +kernel) k

/-- **Every waveform on eight pins, of any length, from every host that keeps up.** Bit `b` of `w s`
is the level of GPIO `b` in step `s`, and the waveform has `4 * n` steps. From reset, the host loads
the program `eight` over the SPI pins, queues the first words `q` of the waveform (`wordsOf`) if it
likes, up to four, switches the machine on, and then sends the others in any rhythm in which none is
late and none comes before there is room for it (`KeepsUp`). Then every GPIO `b` below 8 has the
level `(w s).getLsbD b` for 88 clocks, from clock `looks 8 0 a + 81 + 88 * s` after the switch on,
for every step. Here `looks 8 0 a` is the first multiple of 8 from clock `a` on, in which the first
word is there. -/
theorem every_waveform_eight_fed (w : Nat → BitVec 8) (n : Nat) {a : Nat} {q : List Word} {xs : List SpiAct} (k : KeepsUp 0 8 352 88 (wordsOf 8 4 (fun s b => (w s).getLsbD b) n) a q xs) :
    let out := outIn (loopF ((bootThen (loadW 0 eight ++ txW 0 q) 1 xs).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ s b j, s < 4 * n → b < 8 → j < 88 → pinDrive b (out (onClock (loadW 0 eight) q.length + (looks 8 0 a + 81 + 88 * s + j))) = some ((w s).getLsbD b) := by
  intro out s b j hs hb hj
  obtain ⟨hk, v, h1, h2⟩ := wordsOf_bit (w := 8) (levels := fun s b => (w s).getLsbD b) rfl hs hb
  have h3 := eight_fed k _ v h1 _ b j hk hb hj
  rw [Nat.div_add_mod, h2, Nat.zero_add] at h3
  exact h3

/-- The program `eight` plays the host's words on GPIO 0 to 7, byte after byte from the lowest one
on, 88 clocks for each. -/
theorem eight_plays (vs : List Word) :
    let out := outIn (loopF ((bootThen (loadW 0 eight) 1 (feed 0 352 vs 500)).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ i v, vs[i]? = some v → ∀ k q j, k < 4 → q < 8 → j < 88 →
      pinDrive (0 + q) (out (onClock (loadW 0 eight) 0 + (first 8 11 + 88 * (4 * i + k) + j))) = some (v.getLsbD (8 * k + q)) := by
  have key := eight_fed (feed_keepsUp (by decide) (by decide) (by decide) (by decide) vs (r := 500))
  rw [show loadW 0 eight ++ txW 0 [] = loadW 0 eight from List.append_nil _] at key
  exact key

/-- **Every waveform on eight pins, of any length.** Bit `q` of `w s` is the level of GPIO `q` in
step `s`, and the waveform has `4 * n` steps. There are `n` words for it. From reset, the host loads
the program `eight` over the SPI pins, switches the machine on, and sends these words, one every 352
clocks. Then every GPIO `q` below 8 has the level `(w s).getLsbD q` for 88 clocks, from clock
`409 + 88 * s` after the switch on, for every step. -/
theorem every_waveform_eight (w : Nat → BitVec 8) (n : Nat) : ∃ vs : List Word, vs.length = n ∧
    let out := outIn (loopF ((bootThen (loadW 0 eight) 1 (feed 0 352 vs 500)).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    ∀ s q j, s < 4 * n → q < 8 → j < 88 → pinDrive q (out (onClock (loadW 0 eight) 0 + (409 + 88 * s + j))) = some ((w s).getLsbD q) := by
  obtain ⟨vs, h1, h2⟩ := plays_every (D := 8) (L := 11) (p := 0) (w := 8) (n := 4) (r := 500) rfl eight_plays (fun s q => (w s).getLsbD q) n
  exact ⟨vs, h1, fun s q j hs hq hj => by have := h2 s q j hs hq hj; rwa [Nat.zero_add] at this⟩

end Wave.Player
