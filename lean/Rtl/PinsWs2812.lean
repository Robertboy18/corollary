import Rtl.Boot
import Corollary.Proofs.Ws2812

/-!
# WS2812 pins

These are theorems about the Verilog with the WS2812 program on it. After a reset the host loads the
program on machine 1 over the SPI port, queues one colour word, switches the machine on and leaves
the port alone. What we look at is the level and the output enable of `uio[7]` on every clock from
reset to the end of the run (`pinDrive`).

`pins_ws2812` is about the image as `corollary emit` writes it, at divider 1. `pins_ws2812_div3` has
divider 3, the setting for LEDs, where a bit takes 30 clocks: 800 kbit/s at 24 MHz and 833.3 kbit/s
at 25 MHz. Both are for every value of the green byte, with red and blue zero.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The writes of a host that sends one colour to a WS2812 LED, with the green byte `g` and no red
or blue, at divider `d`. -/
def ws2812W (d : Nat) (g : BitVec 8) : List (BitVec 7 × Word) := bootW ws2812Sm (ws2812 d) [ws2812Word g 0 0]

/-- If the model sends every colour as it should (`h`), so does the Verilog in the session
`ws2812W`. `l` is what the pin shows before that, while the program is loaded. -/
theorem ws2812_drives_pins {d n m : Nat} (hn : 3 + n = 3 * d + 1 + 24 * 10 * d + m)
    (hb : Boots (loadW ws2812Sm (ws2812 d)) (loaded ws2812Sm (ws2812 d))) {l : List (Nat × Option Bool)}
    (ho : Lanes.squash (Lanes.mapRuns (pinDrive ws2812Pin) (bootRuns (loadW ws2812Sm (ws2812 d)) ++ [(326 * 1 + 323, (loaded ws2812Sm (ws2812 d)).outputs)])) =
      Lanes.squash l)
    (hm : ∀ g, blindTwice (ws2812Start d g) = true)
    (h : ∀ g, (runCollect (ws2812Start d g) (constEnv (BitVec.allOnes 20)) (3 * d + 1 + 24 * 10 * d + m)).1.map (pinDrive ws2812Pin) =
      (ws2812Expected d g m).map some) (g : BitVec 8) :
    (onPins (ws2812W d g) n (constEnv (BitVec.allOnes 20))).1.map (pinDrive ws2812Pin) = Lanes.expand l ++ (ws2812Expected d g m).map some := by
  have hs : (loaded ws2812Sm (ws2812 d)).sms.size = numSM := (atRest_iff.mp hb.rest).1
  have key := onPins_stim hb (sm := ws2812Sm) (by decide) [ws2812Word g 0 0] (1 <<< ws2812Sm) n (s := [(0, BitVec.allOnes 20)])
    (s' := [(0, BitVec.allOnes 20)]) (S := ws2812Start d g) (by simp [highUntil]) (by simp) (ready_eq 1 2 _ hs)
    (settles_blind (hm g) _ _ _)
  simp only [List.length_singleton] at key
  rw [ws2812W, bootW, txW, List.map_nil, constEnv, key.1, List.map_append, hn, outsBefore_map _ ho, ← h g]
  rfl

/-- **One colour word at the pins, with the emitted image.** `uio[7]` is high impedance for 3,258
clocks from reset, until the load has switched its driver on. From then on it's driven in every
clock. It's low for 977 clocks, and then comes `ws2812Expected 1 g 20`: low for 4 clocks, the 24
bits of the word, green first, each 10 clocks long and high for 7 (a one) or 2 (a zero), and low for
20 clocks. -/
theorem pins_ws2812 (g : BitVec 8) : (onPins (ws2812W 1 g) 261 (constEnv (BitVec.allOnes 20))).1.map (pinDrive ws2812Pin) =
    List.replicate 3258 none ++ List.replicate 977 (some false) ++ (ws2812Expected 1 g 20).map some := by
  have h := ws2812_drives_pins (d := 1) (n := 261) (m := 20) (l := [(3258, none), (977, some false)]) (by decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ws2812_drives_div1 g
  simpa only [Lanes.expand_cons, Lanes.expand_nil, List.append_nil] using h

/-- **One colour word at the pins at divider 3.** The load and the clocks after it are as in
`pins_ws2812`, high impedance for 3,258 clocks and low for 977. Then comes `ws2812Expected 3 g 20`:
low for 10 clocks, the 24 bits of the word, each 30 clocks long and high for 21 (a one) or 6 (a
zero), and low for 20 clocks. -/
theorem pins_ws2812_div3 (g : BitVec 8) : (onPins (ws2812W 3 g) 747 (constEnv (BitVec.allOnes 20))).1.map (pinDrive ws2812Pin) =
    List.replicate 3258 none ++ List.replicate 977 (some false) ++ (ws2812Expected 3 g 20).map some := by
  have h := ws2812_drives_pins (d := 3) (n := 747) (m := 20) (l := [(3258, none), (977, some false)]) (by decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ws2812_drives_div3 g
  simpa only [Lanes.expand_cons, Lanes.expand_nil, List.append_nil] using h

end Rtl.Chip
