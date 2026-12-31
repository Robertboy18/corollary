import Corollary.Proofs.Drives
import Corollary.Programs.Ws2812

/-!
# Checking WS2812 color data

WS2812 is the chip in most addressable LEDs. It has one data wire and no clock: every bit starts
high, and a 1 stays high for longer than a 0. So the timing is all there is, and that's what the
theorems are about. `d` is the divider.

* `ws2812_waveform_div1`, `ws2812_waveform_div3`: for every value of green (red and blue are zero),
  a colour word becomes the right waveform. After `3d + 1` idle cycles each 1 is `7d` high and then
  `3d` low, and each 0 is `2d` high and then `8d` low.
* `ws2812_drives_div1`, `ws2812_drives_div3`: the chip really drives the pin in every cycle of these
  runs, with those levels.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The chip with the LED driver at divider `d`, switched on, and one colour in its TX FIFO. -/
def ws2812Start (d : Nat) (g : BitVec 8) : ChipState :=
  push (enable (loaded ws2812Sm (ws2812 d)) (1 <<< ws2812Sm)) ws2812Sm (ws2812Word g 0 0)

/-- The levels on the pin: before the first bit, for 24 bits of `10d` cycles each, and for `m` idle
cycles. -/
def ws2812Trace (d : Nat) (g : BitVec 8) (m : Nat) : List Bool :=
  pinTrace (runCollect (ws2812Start d g) (constEnv (BitVec.allOnes 20)) (3 * d + 1 + 24 * 10 * d + m)).1 ws2812Pin

/-- One bit: `2d` cycles high, `5d` cycles at the level of the bit, `3d` cycles low. -/
def ws2812BitWave (d : Nat) (bit : Bool) : List Bool :=
  List.replicate (2 * d) true ++ List.replicate (5 * d) bit ++ List.replicate (3 * d) false

/-- What the levels have to be for the colour with this green. -/
def ws2812Expected (d : Nat) (g : BitVec 8) (m : Nat) : List Bool :=
  let word := ws2812Word g 0 0
  List.replicate (3 * d + 1) false ++
    ((List.range 24).map (fun i => word.getLsbD (31 - i))).flatMap (ws2812BitWave d) ++
    List.replicate m false

/-- `ws2812Expected` in runs of equal levels. -/
def ws2812Runs (d : Nat) (g : BitVec 8) (m : Nat) : List (Nat × Bool) :=
  (3 * d + 1, false) ::
    ((List.range 24).map (fun i => (ws2812Word g 0 0).getLsbD (31 - i))).flatMap
      (fun bit => [(2 * d, true), (5 * d, bit), (3 * d, false)]) ++ [(m, false)]

/-- `ws2812Runs` and `ws2812Expected` are the same levels. -/
theorem ws2812Expected_eq (d : Nat) (g : BitVec 8) (m : Nat) :
    ws2812Expected d g m = Lanes.expand (ws2812Runs d g m) := by
  have : ∀ l : List Bool, l.flatMap (ws2812BitWave d) =
      Lanes.expand (l.flatMap fun bit => [(2 * d, true), (5 * d, bit), (3 * d, false)]) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [ih, ws2812BitWave]
  simp only [ws2812Expected, ws2812Runs, this]
  simp [Lanes.expand_append]

/-- If one evaluation over every value of green finds the right levels, then the chip drives them
for each value. -/
theorem ws2812_drives_of_check {d m : Nat}
    (hs : (enable (loaded ws2812Sm (ws2812 d)) (1 <<< ws2812Sm)).sms.size = numSM)
    (h : Lanes.check (2 ^ 8) (enable (loaded ws2812Sm (ws2812 d)) (1 <<< ws2812Sm)) (fun _ => [(0, BitVec.allOnes 20)])
      (fun _ => 3 * d + 1 + 24 * 10 * d + m) (Lanes.still 8 (3 * d + 1 + 24 * 10 * d + m))
      [Lanes.start 8 (enable (loaded ws2812Sm (ws2812 d)) (1 <<< ws2812Sm)) [(1, fun g => ws2812Word g 0 0)] .stim .idle]
      (List.range (2 ^ 8)) (fun a r _ => Lanes.squash (Lanes.mapRuns (fun x => pinDrive ws2812Pin x.1) r) ==
        Lanes.squash (Lanes.mapRuns some (ws2812Runs d (BitVec.ofNat 8 a) m))) = true) (g : BitVec 8) :
    (runCollect (ws2812Start d g) (constEnv (BitVec.allOnes 20)) (3 * d + 1 + 24 * 10 * d + m)).1.map (pinDrive ws2812Pin) =
      (ws2812Expected d g m).map some := by
  obtain ⟨r, h1, h2⟩ := Lanes.collect_all (w := 8) (N := fun _ => 3 * d + 1 + 24 * 10 * d + m)
    (sched := fun _ => [(0, BitVec.allOnes 20)])
    (P := fun g r _ _ => Lanes.squash (Lanes.mapRuns (fun x => pinDrive ws2812Pin x.1) r) ==
      Lanes.squash (Lanes.mapRuns some (ws2812Runs d g m)))
    hs h (st := ws2812Start d) (env := fun _ => constEnv (BitVec.allOnes 20)) (fun _ => rfl) (fun _ => rfl) g
  rw [h1, List.map_map, ws2812Expected_eq, Lanes.map_expand, Lanes.map_expand]
  exact Lanes.expand_congr (eq_of_beq h2)

/-- **The chip drives the right waveform for every value of green**, at divider 1. -/
theorem ws2812_drives_div1 : ∀ g : BitVec 8,
    (runCollect (ws2812Start 1 g) (constEnv (BitVec.allOnes 20)) (3 * 1 + 1 + 24 * 10 * 1 + 20)).1.map (pinDrive ws2812Pin) =
      (ws2812Expected 1 g 20).map some :=
  ws2812_drives_of_check (by decide +kernel) (by decide +kernel)

/-- **The chip drives the right waveform for every value of green**, at divider 3, the setting for a
25 MHz clock (1.2 us per bit). -/
theorem ws2812_drives_div3 : ∀ g : BitVec 8,
    (runCollect (ws2812Start 3 g) (constEnv (BitVec.allOnes 20)) (3 * 3 + 1 + 24 * 10 * 3 + 20)).1.map (pinDrive ws2812Pin) =
      (ws2812Expected 3 g 20).map some :=
  ws2812_drives_of_check (by decide +kernel) (by decide +kernel)

/-- **Every value of green has the right waveform**, at divider 1 (red and blue are zero). -/
theorem ws2812_waveform_div1 : ∀ g : BitVec 8, ws2812Trace 1 g 20 = ws2812Expected 1 g 20 :=
  fun g => pinTrace_of_pinDrive (ws2812_drives_div1 g)

/-- **Every value of green has the right waveform**, at divider 3, the setting for a 25 MHz clock
(1.2 us per bit). -/
theorem ws2812_waveform_div3 : ∀ g : BitVec 8, ws2812Trace 3 g 20 = ws2812Expected 3 g 20 :=
  fun g => pinTrace_of_pinDrive (ws2812_drives_div3 g)

end Corollary.Proofs
