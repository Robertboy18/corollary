import Rtl.ChipA
set_option linter.all false

/-!
# What a write by the host does, address by address (5 of 6)

The theorem `w_a` is about a write to the register address `a`, on the chip of the model with its
parts listed one by one (`mk`). It says what the write does to each part by itself: to the three
machines, to their settings, and to the registers that they share. `post_mk` in `Rtl/ChipB.lean` puts
the addresses together. The theorems are spread over 6 files, so that Lean can check them in
parallel.

Written by `tools/rtl/mkwrites.py`.
-/

namespace Rtl.Chip
open Corollary
open Rtl.Bridge (MOp preM postM clockM stepSM_def)

variable (s0 s1 s2 : SMState) (c0 c1 c2 : SMConfig) (im : Fin 32 → BitVec 16) (en : BitVec 4) (sh : Shared) (g : GpioCfg)
  (y1 y2 : BitVec 20)

/-- A write to address 5. -/
theorem w_5 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 5#7 v =
    mk (postM (opFor 0 (some (.write 5#7 v))) s0) (postM (opFor 1 (some (.write 5#7 v))) s1) (postM (opFor 2 (some (.write 5#7 v))) s2) (cfgW 0 (some (.write 5#7 v)) c0) (cfgW 1 (some (.write 5#7 v)) c1)
      (cfgW 2 (some (.write 5#7 v)) c2) im (enW (some (.write 5#7 v)) en) { sh with irq := irqW (some (.write 5#7 v)) sh.irq } (gpioW (some (.write 5#7 v)) g) y1 y2 := rfl
/-- A write to address 11. -/
theorem w_11 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 11#7 v =
    mk (postM (opFor 0 (some (.write 11#7 v))) s0) (postM (opFor 1 (some (.write 11#7 v))) s1) (postM (opFor 2 (some (.write 11#7 v))) s2) (cfgW 0 (some (.write 11#7 v)) c0) (cfgW 1 (some (.write 11#7 v)) c1)
      (cfgW 2 (some (.write 11#7 v)) c2) im (enW (some (.write 11#7 v)) en) { sh with irq := irqW (some (.write 11#7 v)) sh.irq } (gpioW (some (.write 11#7 v)) g) y1 y2 := rfl
/-- A write to address 17. -/
theorem w_17 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 17#7 v =
    mk (postM (opFor 0 (some (.write 17#7 v))) s0) (postM (opFor 1 (some (.write 17#7 v))) s1) (postM (opFor 2 (some (.write 17#7 v))) s2) (cfgW 0 (some (.write 17#7 v)) c0) (cfgW 1 (some (.write 17#7 v)) c1)
      (cfgW 2 (some (.write 17#7 v)) c2) im (enW (some (.write 17#7 v)) en) { sh with irq := irqW (some (.write 17#7 v)) sh.irq } (gpioW (some (.write 17#7 v)) g) y1 y2 := by
  show (if s1.tx.isFull then _ else _ : ChipState) = mk _ (if s1.tx.isFull then _ else _) _ _ _ _ _ _ _ _ _ _
  split <;> rfl
/-- A write to address 23. -/
theorem w_23 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 23#7 v =
    mk (postM (opFor 0 (some (.write 23#7 v))) s0) (postM (opFor 1 (some (.write 23#7 v))) s1) (postM (opFor 2 (some (.write 23#7 v))) s2) (cfgW 0 (some (.write 23#7 v)) c0) (cfgW 1 (some (.write 23#7 v)) c1)
      (cfgW 2 (some (.write 23#7 v)) c2) im (enW (some (.write 23#7 v)) en) { sh with irq := irqW (some (.write 23#7 v)) sh.irq } (gpioW (some (.write 23#7 v)) g) y1 y2 := rfl
/-- A write to address 29. -/
theorem w_29 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 29#7 v =
    mk (postM (opFor 0 (some (.write 29#7 v))) s0) (postM (opFor 1 (some (.write 29#7 v))) s1) (postM (opFor 2 (some (.write 29#7 v))) s2) (cfgW 0 (some (.write 29#7 v)) c0) (cfgW 1 (some (.write 29#7 v)) c1)
      (cfgW 2 (some (.write 29#7 v)) c2) im (enW (some (.write 29#7 v)) en) { sh with irq := irqW (some (.write 29#7 v)) sh.irq } (gpioW (some (.write 29#7 v)) g) y1 y2 := rfl
/-- A write to address 35. -/
theorem w_35 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 35#7 v =
    mk (postM (opFor 0 (some (.write 35#7 v))) s0) (postM (opFor 1 (some (.write 35#7 v))) s1) (postM (opFor 2 (some (.write 35#7 v))) s2) (cfgW 0 (some (.write 35#7 v)) c0) (cfgW 1 (some (.write 35#7 v)) c1)
      (cfgW 2 (some (.write 35#7 v)) c2) im (enW (some (.write 35#7 v)) en) { sh with irq := irqW (some (.write 35#7 v)) sh.irq } (gpioW (some (.write 35#7 v)) g) y1 y2 := rfl
/-- A write to address 41. -/
theorem w_41 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 41#7 v =
    mk (postM (opFor 0 (some (.write 41#7 v))) s0) (postM (opFor 1 (some (.write 41#7 v))) s1) (postM (opFor 2 (some (.write 41#7 v))) s2) (cfgW 0 (some (.write 41#7 v)) c0) (cfgW 1 (some (.write 41#7 v)) c1)
      (cfgW 2 (some (.write 41#7 v)) c2) im (enW (some (.write 41#7 v)) en) { sh with irq := irqW (some (.write 41#7 v)) sh.irq } (gpioW (some (.write 41#7 v)) g) y1 y2 := rfl
/-- A write to address 47. -/
theorem w_47 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 47#7 v =
    mk (postM (opFor 0 (some (.write 47#7 v))) s0) (postM (opFor 1 (some (.write 47#7 v))) s1) (postM (opFor 2 (some (.write 47#7 v))) s2) (cfgW 0 (some (.write 47#7 v)) c0) (cfgW 1 (some (.write 47#7 v)) c1)
      (cfgW 2 (some (.write 47#7 v)) c2) im (enW (some (.write 47#7 v)) en) { sh with irq := irqW (some (.write 47#7 v)) sh.irq } (gpioW (some (.write 47#7 v)) g) y1 y2 := rfl
/-- A write to address 53. -/
theorem w_53 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 53#7 v =
    mk (postM (opFor 0 (some (.write 53#7 v))) s0) (postM (opFor 1 (some (.write 53#7 v))) s1) (postM (opFor 2 (some (.write 53#7 v))) s2) (cfgW 0 (some (.write 53#7 v)) c0) (cfgW 1 (some (.write 53#7 v)) c1)
      (cfgW 2 (some (.write 53#7 v)) c2) im (enW (some (.write 53#7 v)) en) { sh with irq := irqW (some (.write 53#7 v)) sh.irq } (gpioW (some (.write 53#7 v)) g) y1 y2 := rfl
/-- A write to address 59. -/
theorem w_59 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 59#7 v =
    mk (postM (opFor 0 (some (.write 59#7 v))) s0) (postM (opFor 1 (some (.write 59#7 v))) s1) (postM (opFor 2 (some (.write 59#7 v))) s2) (cfgW 0 (some (.write 59#7 v)) c0) (cfgW 1 (some (.write 59#7 v)) c1)
      (cfgW 2 (some (.write 59#7 v)) c2) im (enW (some (.write 59#7 v)) en) { sh with irq := irqW (some (.write 59#7 v)) sh.irq } (gpioW (some (.write 59#7 v)) g) y1 y2 := rfl

end Rtl.Chip
