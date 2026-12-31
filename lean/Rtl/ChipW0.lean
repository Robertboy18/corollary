import Rtl.ChipA
set_option linter.all false

/-!
# What a write by the host does, address by address (1 of 6)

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

/-- A write to address 1. -/
theorem w_1 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 1#7 v =
    mk (postM (opFor 0 (some (.write 1#7 v))) s0) (postM (opFor 1 (some (.write 1#7 v))) s1) (postM (opFor 2 (some (.write 1#7 v))) s2) (cfgW 0 (some (.write 1#7 v)) c0) (cfgW 1 (some (.write 1#7 v)) c1)
      (cfgW 2 (some (.write 1#7 v)) c2) im (enW (some (.write 1#7 v)) en) { sh with irq := irqW (some (.write 1#7 v)) sh.irq } (gpioW (some (.write 1#7 v)) g) y1 y2 := rfl
/-- A write to address 7. -/
theorem w_7 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 7#7 v =
    mk (postM (opFor 0 (some (.write 7#7 v))) s0) (postM (opFor 1 (some (.write 7#7 v))) s1) (postM (opFor 2 (some (.write 7#7 v))) s2) (cfgW 0 (some (.write 7#7 v)) c0) (cfgW 1 (some (.write 7#7 v)) c1)
      (cfgW 2 (some (.write 7#7 v)) c2) im (enW (some (.write 7#7 v)) en) { sh with irq := irqW (some (.write 7#7 v)) sh.irq } (gpioW (some (.write 7#7 v)) g) y1 y2 := rfl
/-- A write to address 13. -/
theorem w_13 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 13#7 v =
    mk (postM (opFor 0 (some (.write 13#7 v))) s0) (postM (opFor 1 (some (.write 13#7 v))) s1) (postM (opFor 2 (some (.write 13#7 v))) s2) (cfgW 0 (some (.write 13#7 v)) c0) (cfgW 1 (some (.write 13#7 v)) c1)
      (cfgW 2 (some (.write 13#7 v)) c2) im (enW (some (.write 13#7 v)) en) { sh with irq := irqW (some (.write 13#7 v)) sh.irq } (gpioW (some (.write 13#7 v)) g) y1 y2 := rfl
/-- A write to address 19. -/
theorem w_19 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 19#7 v =
    mk (postM (opFor 0 (some (.write 19#7 v))) s0) (postM (opFor 1 (some (.write 19#7 v))) s1) (postM (opFor 2 (some (.write 19#7 v))) s2) (cfgW 0 (some (.write 19#7 v)) c0) (cfgW 1 (some (.write 19#7 v)) c1)
      (cfgW 2 (some (.write 19#7 v)) c2) im (enW (some (.write 19#7 v)) en) { sh with irq := irqW (some (.write 19#7 v)) sh.irq } (gpioW (some (.write 19#7 v)) g) y1 y2 := rfl
/-- A write to address 25. -/
theorem w_25 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 25#7 v =
    mk (postM (opFor 0 (some (.write 25#7 v))) s0) (postM (opFor 1 (some (.write 25#7 v))) s1) (postM (opFor 2 (some (.write 25#7 v))) s2) (cfgW 0 (some (.write 25#7 v)) c0) (cfgW 1 (some (.write 25#7 v)) c1)
      (cfgW 2 (some (.write 25#7 v)) c2) im (enW (some (.write 25#7 v)) en) { sh with irq := irqW (some (.write 25#7 v)) sh.irq } (gpioW (some (.write 25#7 v)) g) y1 y2 := rfl
/-- A write to address 31. -/
theorem w_31 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 31#7 v =
    mk (postM (opFor 0 (some (.write 31#7 v))) s0) (postM (opFor 1 (some (.write 31#7 v))) s1) (postM (opFor 2 (some (.write 31#7 v))) s2) (cfgW 0 (some (.write 31#7 v)) c0) (cfgW 1 (some (.write 31#7 v)) c1)
      (cfgW 2 (some (.write 31#7 v)) c2) im (enW (some (.write 31#7 v)) en) { sh with irq := irqW (some (.write 31#7 v)) sh.irq } (gpioW (some (.write 31#7 v)) g) y1 y2 := rfl
/-- A write to address 37. -/
theorem w_37 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 37#7 v =
    mk (postM (opFor 0 (some (.write 37#7 v))) s0) (postM (opFor 1 (some (.write 37#7 v))) s1) (postM (opFor 2 (some (.write 37#7 v))) s2) (cfgW 0 (some (.write 37#7 v)) c0) (cfgW 1 (some (.write 37#7 v)) c1)
      (cfgW 2 (some (.write 37#7 v)) c2) im (enW (some (.write 37#7 v)) en) { sh with irq := irqW (some (.write 37#7 v)) sh.irq } (gpioW (some (.write 37#7 v)) g) y1 y2 := rfl
/-- A write to address 43. -/
theorem w_43 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 43#7 v =
    mk (postM (opFor 0 (some (.write 43#7 v))) s0) (postM (opFor 1 (some (.write 43#7 v))) s1) (postM (opFor 2 (some (.write 43#7 v))) s2) (cfgW 0 (some (.write 43#7 v)) c0) (cfgW 1 (some (.write 43#7 v)) c1)
      (cfgW 2 (some (.write 43#7 v)) c2) im (enW (some (.write 43#7 v)) en) { sh with irq := irqW (some (.write 43#7 v)) sh.irq } (gpioW (some (.write 43#7 v)) g) y1 y2 := rfl
/-- A write to address 49. -/
theorem w_49 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 49#7 v =
    mk (postM (opFor 0 (some (.write 49#7 v))) s0) (postM (opFor 1 (some (.write 49#7 v))) s1) (postM (opFor 2 (some (.write 49#7 v))) s2) (cfgW 0 (some (.write 49#7 v)) c0) (cfgW 1 (some (.write 49#7 v)) c1)
      (cfgW 2 (some (.write 49#7 v)) c2) im (enW (some (.write 49#7 v)) en) { sh with irq := irqW (some (.write 49#7 v)) sh.irq } (gpioW (some (.write 49#7 v)) g) y1 y2 := rfl
/-- A write to address 55. -/
theorem w_55 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 55#7 v =
    mk (postM (opFor 0 (some (.write 55#7 v))) s0) (postM (opFor 1 (some (.write 55#7 v))) s1) (postM (opFor 2 (some (.write 55#7 v))) s2) (cfgW 0 (some (.write 55#7 v)) c0) (cfgW 1 (some (.write 55#7 v)) c1)
      (cfgW 2 (some (.write 55#7 v)) c2) im (enW (some (.write 55#7 v)) en) { sh with irq := irqW (some (.write 55#7 v)) sh.irq } (gpioW (some (.write 55#7 v)) g) y1 y2 := rfl
/-- A write to address 61. -/
theorem w_61 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 61#7 v =
    mk (postM (opFor 0 (some (.write 61#7 v))) s0) (postM (opFor 1 (some (.write 61#7 v))) s1) (postM (opFor 2 (some (.write 61#7 v))) s2) (cfgW 0 (some (.write 61#7 v)) c0) (cfgW 1 (some (.write 61#7 v)) c1)
      (cfgW 2 (some (.write 61#7 v)) c2) im (enW (some (.write 61#7 v)) en) { sh with irq := irqW (some (.write 61#7 v)) sh.irq } (gpioW (some (.write 61#7 v)) g) y1 y2 := rfl

end Rtl.Chip
