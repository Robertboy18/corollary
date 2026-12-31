import Pio.Session

/-!
# Where PIO and Corollary differ

`every` has conditions on the run of a program. For each of them there is a program here with which
the chip and the RP2040 don't do the same, so none of these conditions can be dropped. There is one
more for a clock divider of 0. The other conditions of `Config.Fits` are about what the chip doesn't
have (a fraction of the divider, joined FIFOs, the fourth bit of STATUS_N), or are the datasheet's
own ranges. The kernel evaluates both sides.

These are about the machines, and both sides get the same levels of the pins. The last ones are
about the way in, from a pad to the machines. How much later the RP2040 sees a level depends on the
pin and on who drives it. `differs_input` is a program that reads an input while it changes: three
clocks there and two here. `differs_readback` is one that reads its own output: four clocks there,
and here one on GPIO 8, which has no way in at all, and three on GPIO 0. `readback_on_pins` has this
one on the RTL pins. So `every_on_pins` is false without its condition that the run is
`steady`.
-/

namespace Pio

open Rtl.Chip (resetF seesF onMiso)

/-- A chip and a block of the RP2040 after `n` clocks from the same start, with the same levels at
their machines. -/
def both (c : Fin 3 → Config) (code : List (BitVec 16)) (on : Fin 3 → Bool) (pc : Fin 3 → BitVec 5) (pads : Nat → BitVec 20) (bus : Nat → Option Bus)
    (n : Nat) : Corollary.ChipState × Option Block :=
  (run (start c (memory code) on pc fun _ => []) pads bus n,
    (Block.start pc fun _ => []).run c (memory code) on (fun t => (run (start c (memory code) on pc fun _ => []) pads bus t).pinsView) bus n)

/-- **Autopull.** `OUT PINS, 32` in a loop waits for a word, which the host writes in clock 3. The
chip shifts it out in clock 4. The RP2040 needs clock 4 to fill the OSR, and shifts in clock 5. -/
theorem differs_autopull :
    let r := both (fun _ => { autopull := true, outCount := 32, wrapTop := 0 }) [0x6000] (· = 0) (fun _ => 0) (fun _ => 0)
      (fun t => if t = 3 then some (.push 0 0xFF) else none)
    (r 5).1.shared.pinsOut = 0xFF ∧ (r 5).2.map (·.out) = some 0 ∧ (r 6).1.shared.pinsOut = 0xFF ∧ (r 6).2.map (·.out) = some 0xFF := by
  decide +kernel

/-- **Autopush into a full FIFO.** `IN PINS, 32` in a loop fills the RX FIFO in four clocks, and the
pads show the number of the clock. The host takes a word out in clock 9. The fifth word of the
RP2040 is what it saw in clock 4, that of the chip is what it saw in clock 9 (both through the
synchronizers, two clocks late). -/
theorem differs_autopush :
    let r := both (fun _ => { autopush := true, wrapTop := 0 }) [0x4000] (· = 0) (fun _ => 0) (fun t => .ofNat 20 t)
      (fun t => if t = 9 then some (.pop 0) else none)
    ((r 10).1.sm 0).rx.data = [0, 0, 1, 7] ∧ (r 10).2.map (·.m0.s.rx) = some [0, 0, 1, 2] := by
  decide +kernel

/-- **An IRQ flag in the clock in which it is raised.** Machine 0 runs `IRQ 0`, machine 1
`WAIT 1 IRQ 0`. Machine 1 of the chip runs after machine 0 and sees the flag in the same clock, and
that of the RP2040 sees it one clock later. -/
theorem differs_irq :
    let r := both (fun _ => {}) [0xC000, 0x0001, 0x20C0, 0x0003] (· ≠ 2) (fun m => if m = 1 then 2 else 0) (fun _ => 0) (fun _ => none)
    ((r 1).1.sm 1).pc = 3 ∧ (r 1).2.map (·.m1.s.pc) = some 2 ∧ ((r 2).1.sm 1).pc = 3 ∧ (r 2).2.map (·.m1.s.pc) = some 3 := by
  decide +kernel

/-- **An IRQ flag that is set and cleared in one clock.** Machine 0 runs `IRQ 0` and machine 1
`IRQ CLEAR 0`. On the RP2040 setting wins (3.2.7). Machine 1 of the chip runs after machine 0 and
clears the flag. -/
theorem differs_clear :
    let r := both (fun _ => {}) [0xC000, 0x0001, 0xC040, 0x0003] (· ≠ 2) (fun m => if m = 1 then 2 else 0) (fun _ => 0) (fun _ => none)
    (r 1).1.shared.irq = 0 ∧ (r 1).2.map (·.irq) = some 1 := by
  decide +kernel

/-- **A fifth word under autopull.** The host writes the words 1 to 5 while the machine is in the
delay of `SET X, 0 [31]`. The RP2040 moves the first one on to the OSR and takes them all. The chip
fills the OSR when the next instruction starts, so its FIFO is full and the fifth word is lost. -/
theorem differs_room :
    let r := both (fun _ => { autopull := true }) [0xFF20] (· = 0) (fun _ => 0) (fun _ => 0)
      (fun t => if t < 5 then some (.push 0 (.ofNat 32 (t + 1))) else none)
    ((r 5).1.sm 0).tx.data = [1, 2, 3, 4] ∧ (r 5).2.map (fun b => (b.m0.s.osr, b.m0.s.tx)) = some (1, [2, 3, 4, 5]) := by
  decide +kernel

/-- **A clock divider of 0** is 1 on the chip and 65536 on the RP2040: two `SET X` in a row. -/
theorem differs_divider :
    let r := both (fun _ => { clkdivInt := 0 }) [0xE021, 0xE022] (· = 0) (fun _ => 0) (fun _ => 0) (fun _ => none)
    ((r 2).1.sm 0).x = 2 ∧ (r 2).2.map (·.m0.s.x) = some 1 := by
  decide +kernel

/-! ## The way in -/

/-- The words that the host gets when a block in the place of the chip, whose machines get the
levels in some `way`, runs `code` on machine 0 and the host reads the RX FIFO once. The machine
starts in clock 15645. -/
def readOnce (way : (BitVec 32 → Option Bus → Block → Option Block) → Inlet → Option Bus → Block → Option Block) (bypass : BitVec 32) (c : Config)
    (code : List (BitVec 16)) (s : List (Nat × BitVec 20)) : Option (List (Option (BitVec 32))) :=
  told {} bypass (way (Block.clock (fun _ => c) (memory code) (· = 0))) (later [.access (.pop 0)]) 15645
    (.still (levelsAt {} ⟨0, 0, 0⟩ (Corollary.Proofs.UartTx.idlePads ⟨0, 0, 0⟩))) (.start (fun _ => 0) fun _ => []) (.stimulus s) []

/-- `SET PINDIRS, 1 [7]`, `SET PINS, 1 [d]`, `IN PINS, 1` and `PUSH`: the pin is low for eight
clocks, and the machine looks at it `d + 1` clocks after the instruction that raises it. -/
def echo (d : Nat) : List (BitVec 16) := [0xE781, .ofNat 16 (0xE001 + 256 * d), 0x4001, 0x8020]

/-- The configuration for `echo`, on GPIO `p`. -/
def echoOn (p : BitVec 5) : Config := { setBase := p, setCount := 1, inBase := p, inShiftdir := false, wrapTop := 3 }

/-- **Reading back an output.** What `echo d` finds for `d` = 0, 1, 2 and 3. The RP2040 sees the new
level after four clocks, or after two with the synchronizer bypassed, as 3.5.6.1 says. Corollary
sees it after one clock on GPIO 8, one of its output pins, and after three on GPIO 0, which is
bidirectional. So with the synchronizer the RP2040 is three clocks behind on GPIO 8 and one on GPIO
0. -/
theorem differs_readback :
    (List.range 4).map (fun d => readOnce asRp2040 0 (echoOn 8) (echo d) []) = [some [some 0], some [some 0], some [some 0], some [some 1]] ∧
    (List.range 4).map (fun d => readOnce asRp2040 (BitVec.allOnes 32) (echoOn 8) (echo d) []) =
      [some [some 0], some [some 1], some [some 1], some [some 1]] ∧
    (List.range 4).map (fun d => readOnce asChip 0 (echoOn 8) (echo d) []) = [some [some 1], some [some 1], some [some 1], some [some 1]] ∧
    (List.range 4).map (fun d => readOnce asRp2040 0 (echoOn 0) (echo d) []) = [some [some 0], some [some 0], some [some 0], some [some 1]] ∧
    (List.range 4).map (fun d => readOnce asChip 0 (echoOn 0) (echo d) []) = [some [some 0], some [some 0], some [some 1], some [some 1]] := by
  decide +kernel

/-- **An input that changes.** `IN PINS, 1` eight times and `PUSH`, on GPIO 15, which falls four
clocks after the machine has started. Corollary sees it fall two clocks later, the RP2040 three, or
one with the synchronizer bypassed. -/
theorem differs_input :
    let c : Config := { inBase := 15, inShiftdir := false, wrapTop := 8 }
    let code : List (BitVec 16) := List.replicate 8 0x4001 ++ [0x8020]
    let s := [(15649, ~~~(1#20 <<< 15))]
    readOnce asChip 0 c code s = some [some 0b11111100] ∧ readOnce asRp2040 0 c code s = some [some 0b11111110] ∧
      readOnce asRp2040 (BitVec.allOnes 32) c code s = some [some 0b11111000] := by
  decide +kernel

/-- **On the Verilog.** From reset, the host loads `echo 0` for GPIO 8, switches machine 0 on and
reads its RX FIFO. The datasheet says what an RP2040 does in the place of the chip, and the Verilog
does not do that: the host reads 1, and from the RP2040 it would read 0. -/
theorem readback_on_pins :
    let c : Fin 3 → Config := fun _ => echoOn 8
    let xs := host (loadAll c (memory (echo 0)) (fun _ => 0) ++ queue (fun _ => []) ++ [switchOn (· = 0)]) [.access (.pop 0)]
    Manual c (memory (echo 0)) (· = 0) ∧
    ∃ r, onBoard {} 0 (asRp2040 (Block.clock c (memory (echo 0)) (· = 0))) (loading fun _ => []) (.start (fun _ => 0) fun _ => []) [.access (.pop 0)]
        (.stimulus []) = some r ∧ r.words = [some 0] ∧ seesF xs 0 resetF (.stimulus []) = [onMiso 1] ∧ ¬ Plays xs (.stimulus []) r := by
  intro c xs
  have hc : Manual c (memory (echo 0)) (· = 0) :=
    ⟨fun _ => by decide, fun _ => ⟨rfl, rfl⟩, by decide +kernel, Or.inl ⟨0, fun _ h => decide_eq_false h⟩⟩
  have nf : ∀ (m : Fin 3) (w : BitVec 16), Act.access (.force m w) ∉ [Act.access (.pop 0)] := fun m w h => by simp at h
  obtain ⟨r, h1, -⟩ := every_on_pins (c := c) (mem := memory (echo 0)) (on := (· = 0)) (fun _ => 0) (q := fun _ => []) (fun _ => Nat.zero_le _) nf hc 0 (.stimulus [])
  obtain ⟨r', h2, h3⟩ := chip_on_pins (c := c) (mem := memory (echo 0)) (on := (· = 0)) (fun _ => 0) (q := fun _ => []) (fun _ => Nat.zero_le _) nf hc 0 (.stimulus [])
  have t1 := onBoard_told (g := {}) (bypass := 0) (clock := asRp2040 (Block.clock c (memory (echo 0)) (· = 0))) (os := loading fun _ => [])
    (b := .start (fun _ => 0) fun _ => []) (acts := [.access (.pop 0)]) (s := []) rfl
  have t2 := onBoard_told (g := {}) (bypass := 0) (clock := asChip (Block.clock c (memory (echo 0)) (· = 0))) (os := loading fun _ => [])
    (b := .start (fun _ => 0) fun _ => []) (acts := [.access (.pop 0)]) (s := []) rfl
  rw [h1, show (loading fun _ => []).length + 323 = 15645 by rw [loading, List.length_replicate]; rfl] at t1
  rw [h2, show (loading fun _ => []).length + 323 = 15645 by rw [loading, List.length_replicate]; rfl] at t2
  have w1 : r.words = [some 0] := Option.some.inj (t1.trans (by decide +kernel))
  have w2 : r'.words = [some 1] := Option.some.inj (t2.trans (by decide +kernel))
  have only : ∀ {v : BitVec 32} {got : List (BitVec 32)}, Tells [some v] got → got = [v] := fun h => tells_some.mp h
  have sees : seesF xs 0 resetF (.stimulus []) = [onMiso 1] := by
    obtain ⟨got, g1, g2⟩ := h3.words
    rw [w2] at g2
    rw [only g2] at g1
    exact g1
  refine ⟨hc, r, h1, w1, sees, fun h => ?_⟩
  obtain ⟨got, g1, g2⟩ := h.words
  rw [w1] at g2
  rw [only g2, sees] at g1
  exact absurd g1 (by decide)

end Pio
