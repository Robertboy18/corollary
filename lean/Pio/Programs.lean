import Pio.Verilog

/-!
# Programs as instruction words

If you have one PIO program and want to know whether it does the same on Corollary as on the RP2040,
start here. A program is a list of 16-bit words in this file, and to get the theorem for it Lean's
kernel only has to look at each word once.

`RunsAlike code on` says of one program what `every_on_pins` says of all. With autopush and autopull
off, the Verilog does with it what a PIO block of the RP2040 does, as long as a pin has the same
level for both whenever the program looks at it (`steady`). `runsAlike` and `runsAlike_all` give
this for a program whose words are `plain`, which the kernel finds out by evaluation. A program none
of whose words looks at a pin is steady in every session (`plain_steady`).
-/

namespace Pio

open Corollary (Env)

/-- **The program `code` runs on the Verilog as on the RP2040**, on the machines `on`. That is
`every_on_pins`: for all configurations that fit and have autopush and autopull off, all start
addresses, up to four words in every TX FIFO at the start, every host that then uses the FIFOs and
the IRQ flags and rests, in any order, but forces no instruction, every environment and every
setting of INPUT_SYNC_BYPASS, the datasheet says what a block of the RP2040 does in the place of the
chip, and if this run is `steady` the Verilog does the same from reset. When the host reads an empty
RX FIFO, the datasheet leaves the word open, and so does this (`Block.reads`). -/
def RunsAlike (code : List (BitVec 16)) (on : Fin 3 → Bool) : Prop :=
  ∀ c : Fin 3 → Config, (∀ m, (c m).Fits) → (∀ m, (c m).autopush = false ∧ (c m).autopull = false) →
    ∀ (pc : Fin 3 → BitVec 5) (q : Fin 3 → List (BitVec 32)), (∀ m, (q m).length ≤ 4) →
      ∀ acts : List Act, (∀ m w, .access (.force m w) ∉ acts) → ∀ (bypass : BitVec 32) (env : Env),
        ∃ r, onBoard {} bypass (asRp2040 (Block.clock c (memory code) on)) (loading q) (.start pc q) acts env = some r ∧
          ((onBoard {} bypass (steady c (memory code) on (Block.clock c (memory code) on)) (loading q) (.start pc q) acts env).isSome = true →
            Plays (host (loadAll c (memory code) pc ++ queue q ++ [switchOn on]) acts) env r)

/-- The datasheet gives every word of `code` a meaning, and none runs data as an instruction. -/
def plain (code : List (BitVec 16)) : Bool := code.all fun w => defined w && !runsData w

/-- What holds for the words of a program and for 0, `JMP 0`, holds for the program memory. -/
theorem memory_words {P : BitVec 16 → Prop} (h0 : P 0) {code : List (BitVec 16)} (h : ∀ w ∈ code, P w) (a : BitVec 5) : P (memory code a) := by
  unfold memory
  rw [List.getD_eq_getElem?_getD]
  cases h1 : code[a.toNat]? with
  | none => exact h0
  | some w => exact h w (List.mem_of_getElem? h1)

/-- If `code` is `plain`, the datasheet gives every word in the program memory a meaning, and none
of them runs data as an instruction. -/
theorem plain_words {code : List (BitVec 16)} (h : plain code = true) (a : BitVec 5) :
    defined (memory code a) = true ∧ runsData (memory code a) = false :=
  memory_words (P := fun w => defined w = true ∧ runsData w = false) (by decide)
    (fun w hw => by have := List.all_eq_true.mp h w hw; simpa using this) a

/-- A program that is `plain` runs on the Verilog as on the RP2040 if one machine runs it, whichever
machine that is. -/
theorem runsAlike {code : List (BitVec 16)} (h : plain code = true) (k : Fin 3) : RunsAlike code (· = k) :=
  fun _ fits off pc _ hq _ nf bypass env =>
    every_on_pins pc hq nf ⟨fits, off, plain_words h, Or.inl ⟨k, fun _ hm => decide_eq_false hm⟩⟩ bypass env

/-- Any machines run the program, each from its own start address, when no instruction waits for an
IRQ flag or clears one. -/
theorem runsAlike_all {code : List (BitVec 16)} (h : plain code = true) (hf : code.any usesFlags = false) (on : Fin 3 → Bool) : RunsAlike code on :=
  fun _ fits off pc _ hq _ nf bypass env =>
    every_on_pins pc hq nf ⟨fits, off, plain_words h, Or.inr (memory_words (P := fun w => usesFlags w = false) (by decide)
      fun w hw => by simpa using List.any_eq_false.mp hf w hw)⟩ bypass env

/-- The instruction looks at a pin: `JMP PIN`, `WAIT GPIO`, `WAIT PIN`, `IN PINS` or a `MOV` from
the pins. -/
def looksAtPins (w : BitVec 16) : Bool :=
  w.extractLsb' 13 3 == 0#3 && w.extractLsb' 5 3 == 6#3 || w.extractLsb' 13 3 == 1#3 && (w.extractLsb' 5 2 == 0#2 || w.extractLsb' 5 2 == 1#2) ||
    w.extractLsb' 13 3 == 2#3 && w.extractLsb' 5 3 == 0#3 || w.extractLsb' 13 3 == 5#3 && w.extractLsb' 0 3 == 0#3

/-- An instruction that doesn't look at a pin has no GPIO in `gpiosOf`. -/
theorem gpiosOf_blind (c : Config) {w : BitVec 16} (h : looksAtPins w = false) : gpiosOf c w = 0 := by
  unfold looksAtPins at h
  unfold gpiosOf
  generalize w.extractLsb' 13 3 = op at h ⊢
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> try rfl
  · exact ite_eq_right fun h' => by rw [h'] at h; exact absurd h (by simp)
  · rw [ite_eq_right fun h' => by rw [h'] at h; exact absurd h (by simp), ite_eq_right fun h' => by rw [h'] at h; exact absurd h (by simp)]
  · exact ite_eq_right fun h' => by rw [h'] at h; exact absurd h (by simp)
  · exact ite_eq_right fun h' => by rw [h'] at h; exact absurd h (by simp)

/-- **A program without an instruction that looks at a pin is steady in every session**, so
`RunsAlike` then has no condition on the run. -/
theorem plain_steady {code : List (BitVec 16)} (hp : code.any looksAtPins = false) {c : Fin 3 → Config} {on : Fin 3 → Bool} (hc : Manual c (memory code) on)
    (pc : Fin 3 → BitVec 5) (q : Fin 3 → List (BitVec 32)) {acts : List Act} (nf : ∀ m w, .access (.force m w) ∉ acts) (bypass : BitVec 32) (env : Env) :
    (onBoard {} bypass (steady c (memory code) on (Block.clock c (memory code) on)) (loading q) (.start pc q) acts env).isSome = true :=
  hc.blind_steady (fun m => memory_words (P := fun w => gpiosOf (c m) w = 0) (gpiosOf_blind (c m) (by decide)) fun w hw =>
    gpiosOf_blind (c m) (by simpa using List.any_eq_false.mp hp w hw)) {} bypass (loading q) (fetches_start pc q) nf env

end Pio
