import Rtl.ChipA
set_option linter.all false

/-!
# What a write by the host does, address by address (2 of 6)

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

/-- A write to address 2. -/
theorem w_2 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 2#7 v =
    mk (postM (opFor 0 (some (.write 2#7 v))) s0) (postM (opFor 1 (some (.write 2#7 v))) s1) (postM (opFor 2 (some (.write 2#7 v))) s2) (cfgW 0 (some (.write 2#7 v)) c0) (cfgW 1 (some (.write 2#7 v)) c1)
      (cfgW 2 (some (.write 2#7 v)) c2) im (enW (some (.write 2#7 v)) en) { sh with irq := irqW (some (.write 2#7 v)) sh.irq } (gpioW (some (.write 2#7 v)) g) y1 y2 := rfl
/-- A write to address 8. -/
theorem w_8 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 8#7 v =
    mk (postM (opFor 0 (some (.write 8#7 v))) s0) (postM (opFor 1 (some (.write 8#7 v))) s1) (postM (opFor 2 (some (.write 8#7 v))) s2) (cfgW 0 (some (.write 8#7 v)) c0) (cfgW 1 (some (.write 8#7 v)) c1)
      (cfgW 2 (some (.write 8#7 v)) c2) im (enW (some (.write 8#7 v)) en) { sh with irq := irqW (some (.write 8#7 v)) sh.irq } (gpioW (some (.write 8#7 v)) g) y1 y2 := rfl
/-- A write to address 14. -/
theorem w_14 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 14#7 v =
    mk (postM (opFor 0 (some (.write 14#7 v))) s0) (postM (opFor 1 (some (.write 14#7 v))) s1) (postM (opFor 2 (some (.write 14#7 v))) s2) (cfgW 0 (some (.write 14#7 v)) c0) (cfgW 1 (some (.write 14#7 v)) c1)
      (cfgW 2 (some (.write 14#7 v)) c2) im (enW (some (.write 14#7 v)) en) { sh with irq := irqW (some (.write 14#7 v)) sh.irq } (gpioW (some (.write 14#7 v)) g) y1 y2 := rfl
/-- A write to address 20. -/
theorem w_20 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 20#7 v =
    mk (postM (opFor 0 (some (.write 20#7 v))) s0) (postM (opFor 1 (some (.write 20#7 v))) s1) (postM (opFor 2 (some (.write 20#7 v))) s2) (cfgW 0 (some (.write 20#7 v)) c0) (cfgW 1 (some (.write 20#7 v)) c1)
      (cfgW 2 (some (.write 20#7 v)) c2) im (enW (some (.write 20#7 v)) en) { sh with irq := irqW (some (.write 20#7 v)) sh.irq } (gpioW (some (.write 20#7 v)) g) y1 y2 := rfl
/-- A write to address 26. -/
theorem w_26 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 26#7 v =
    mk (postM (opFor 0 (some (.write 26#7 v))) s0) (postM (opFor 1 (some (.write 26#7 v))) s1) (postM (opFor 2 (some (.write 26#7 v))) s2) (cfgW 0 (some (.write 26#7 v)) c0) (cfgW 1 (some (.write 26#7 v)) c1)
      (cfgW 2 (some (.write 26#7 v)) c2) im (enW (some (.write 26#7 v)) en) { sh with irq := irqW (some (.write 26#7 v)) sh.irq } (gpioW (some (.write 26#7 v)) g) y1 y2 := rfl
/-- A write to address 32. -/
theorem w_32 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 32#7 v =
    mk (postM (opFor 0 (some (.write 32#7 v))) s0) (postM (opFor 1 (some (.write 32#7 v))) s1) (postM (opFor 2 (some (.write 32#7 v))) s2) (cfgW 0 (some (.write 32#7 v)) c0) (cfgW 1 (some (.write 32#7 v)) c1)
      (cfgW 2 (some (.write 32#7 v)) c2) im (enW (some (.write 32#7 v)) en) { sh with irq := irqW (some (.write 32#7 v)) sh.irq } (gpioW (some (.write 32#7 v)) g) y1 y2 := rfl
/-- A write to address 38. -/
theorem w_38 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 38#7 v =
    mk (postM (opFor 0 (some (.write 38#7 v))) s0) (postM (opFor 1 (some (.write 38#7 v))) s1) (postM (opFor 2 (some (.write 38#7 v))) s2) (cfgW 0 (some (.write 38#7 v)) c0) (cfgW 1 (some (.write 38#7 v)) c1)
      (cfgW 2 (some (.write 38#7 v)) c2) im (enW (some (.write 38#7 v)) en) { sh with irq := irqW (some (.write 38#7 v)) sh.irq } (gpioW (some (.write 38#7 v)) g) y1 y2 := rfl
/-- A write to address 44. -/
theorem w_44 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 44#7 v =
    mk (postM (opFor 0 (some (.write 44#7 v))) s0) (postM (opFor 1 (some (.write 44#7 v))) s1) (postM (opFor 2 (some (.write 44#7 v))) s2) (cfgW 0 (some (.write 44#7 v)) c0) (cfgW 1 (some (.write 44#7 v)) c1)
      (cfgW 2 (some (.write 44#7 v)) c2) im (enW (some (.write 44#7 v)) en) { sh with irq := irqW (some (.write 44#7 v)) sh.irq } (gpioW (some (.write 44#7 v)) g) y1 y2 := rfl
/-- A write to address 50. -/
theorem w_50 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 50#7 v =
    mk (postM (opFor 0 (some (.write 50#7 v))) s0) (postM (opFor 1 (some (.write 50#7 v))) s1) (postM (opFor 2 (some (.write 50#7 v))) s2) (cfgW 0 (some (.write 50#7 v)) c0) (cfgW 1 (some (.write 50#7 v)) c1)
      (cfgW 2 (some (.write 50#7 v)) c2) im (enW (some (.write 50#7 v)) en) { sh with irq := irqW (some (.write 50#7 v)) sh.irq } (gpioW (some (.write 50#7 v)) g) y1 y2 := rfl
/-- A write to address 56. -/
theorem w_56 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 56#7 v =
    mk (postM (opFor 0 (some (.write 56#7 v))) s0) (postM (opFor 1 (some (.write 56#7 v))) s1) (postM (opFor 2 (some (.write 56#7 v))) s2) (cfgW 0 (some (.write 56#7 v)) c0) (cfgW 1 (some (.write 56#7 v)) c1)
      (cfgW 2 (some (.write 56#7 v)) c2) im (enW (some (.write 56#7 v)) en) { sh with irq := irqW (some (.write 56#7 v)) sh.irq } (gpioW (some (.write 56#7 v)) g) y1 y2 := rfl
/-- A write to address 62. -/
theorem w_62 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 62#7 v =
    mk (postM (opFor 0 (some (.write 62#7 v))) s0) (postM (opFor 1 (some (.write 62#7 v))) s1) (postM (opFor 2 (some (.write 62#7 v))) s2) (cfgW 0 (some (.write 62#7 v)) c0) (cfgW 1 (some (.write 62#7 v)) c1)
      (cfgW 2 (some (.write 62#7 v)) c2) im (enW (some (.write 62#7 v)) en) { sh with irq := irqW (some (.write 62#7 v)) sh.irq } (gpioW (some (.write 62#7 v)) g) y1 y2 := rfl

end Rtl.Chip
