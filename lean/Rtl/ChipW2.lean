import Rtl.ChipA
set_option linter.all false

/-!
# What a write by the host does, address by address (3 of 6)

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

/-- A write to address 3. -/
theorem w_3 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 3#7 v =
    mk (postM (opFor 0 (some (.write 3#7 v))) s0) (postM (opFor 1 (some (.write 3#7 v))) s1) (postM (opFor 2 (some (.write 3#7 v))) s2) (cfgW 0 (some (.write 3#7 v)) c0) (cfgW 1 (some (.write 3#7 v)) c1)
      (cfgW 2 (some (.write 3#7 v)) c2) im (enW (some (.write 3#7 v)) en) { sh with irq := irqW (some (.write 3#7 v)) sh.irq } (gpioW (some (.write 3#7 v)) g) y1 y2 := rfl
/-- A write to address 9. -/
theorem w_9 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 9#7 v =
    mk (postM (opFor 0 (some (.write 9#7 v))) s0) (postM (opFor 1 (some (.write 9#7 v))) s1) (postM (opFor 2 (some (.write 9#7 v))) s2) (cfgW 0 (some (.write 9#7 v)) c0) (cfgW 1 (some (.write 9#7 v)) c1)
      (cfgW 2 (some (.write 9#7 v)) c2) im (enW (some (.write 9#7 v)) en) { sh with irq := irqW (some (.write 9#7 v)) sh.irq } (gpioW (some (.write 9#7 v)) g) y1 y2 := rfl
/-- A write to address 15. -/
theorem w_15 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 15#7 v =
    mk (postM (opFor 0 (some (.write 15#7 v))) s0) (postM (opFor 1 (some (.write 15#7 v))) s1) (postM (opFor 2 (some (.write 15#7 v))) s2) (cfgW 0 (some (.write 15#7 v)) c0) (cfgW 1 (some (.write 15#7 v)) c1)
      (cfgW 2 (some (.write 15#7 v)) c2) im (enW (some (.write 15#7 v)) en) { sh with irq := irqW (some (.write 15#7 v)) sh.irq } (gpioW (some (.write 15#7 v)) g) y1 y2 := rfl
/-- A write to address 21. -/
theorem w_21 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 21#7 v =
    mk (postM (opFor 0 (some (.write 21#7 v))) s0) (postM (opFor 1 (some (.write 21#7 v))) s1) (postM (opFor 2 (some (.write 21#7 v))) s2) (cfgW 0 (some (.write 21#7 v)) c0) (cfgW 1 (some (.write 21#7 v)) c1)
      (cfgW 2 (some (.write 21#7 v)) c2) im (enW (some (.write 21#7 v)) en) { sh with irq := irqW (some (.write 21#7 v)) sh.irq } (gpioW (some (.write 21#7 v)) g) y1 y2 := rfl
/-- A write to address 27. -/
theorem w_27 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 27#7 v =
    mk (postM (opFor 0 (some (.write 27#7 v))) s0) (postM (opFor 1 (some (.write 27#7 v))) s1) (postM (opFor 2 (some (.write 27#7 v))) s2) (cfgW 0 (some (.write 27#7 v)) c0) (cfgW 1 (some (.write 27#7 v)) c1)
      (cfgW 2 (some (.write 27#7 v)) c2) im (enW (some (.write 27#7 v)) en) { sh with irq := irqW (some (.write 27#7 v)) sh.irq } (gpioW (some (.write 27#7 v)) g) y1 y2 := rfl
/-- A write to address 33. -/
theorem w_33 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 33#7 v =
    mk (postM (opFor 0 (some (.write 33#7 v))) s0) (postM (opFor 1 (some (.write 33#7 v))) s1) (postM (opFor 2 (some (.write 33#7 v))) s2) (cfgW 0 (some (.write 33#7 v)) c0) (cfgW 1 (some (.write 33#7 v)) c1)
      (cfgW 2 (some (.write 33#7 v)) c2) im (enW (some (.write 33#7 v)) en) { sh with irq := irqW (some (.write 33#7 v)) sh.irq } (gpioW (some (.write 33#7 v)) g) y1 y2 := rfl
/-- A write to address 39. -/
theorem w_39 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 39#7 v =
    mk (postM (opFor 0 (some (.write 39#7 v))) s0) (postM (opFor 1 (some (.write 39#7 v))) s1) (postM (opFor 2 (some (.write 39#7 v))) s2) (cfgW 0 (some (.write 39#7 v)) c0) (cfgW 1 (some (.write 39#7 v)) c1)
      (cfgW 2 (some (.write 39#7 v)) c2) im (enW (some (.write 39#7 v)) en) { sh with irq := irqW (some (.write 39#7 v)) sh.irq } (gpioW (some (.write 39#7 v)) g) y1 y2 := rfl
/-- A write to address 45. -/
theorem w_45 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 45#7 v =
    mk (postM (opFor 0 (some (.write 45#7 v))) s0) (postM (opFor 1 (some (.write 45#7 v))) s1) (postM (opFor 2 (some (.write 45#7 v))) s2) (cfgW 0 (some (.write 45#7 v)) c0) (cfgW 1 (some (.write 45#7 v)) c1)
      (cfgW 2 (some (.write 45#7 v)) c2) im (enW (some (.write 45#7 v)) en) { sh with irq := irqW (some (.write 45#7 v)) sh.irq } (gpioW (some (.write 45#7 v)) g) y1 y2 := rfl
/-- A write to address 51. -/
theorem w_51 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 51#7 v =
    mk (postM (opFor 0 (some (.write 51#7 v))) s0) (postM (opFor 1 (some (.write 51#7 v))) s1) (postM (opFor 2 (some (.write 51#7 v))) s2) (cfgW 0 (some (.write 51#7 v)) c0) (cfgW 1 (some (.write 51#7 v)) c1)
      (cfgW 2 (some (.write 51#7 v)) c2) im (enW (some (.write 51#7 v)) en) { sh with irq := irqW (some (.write 51#7 v)) sh.irq } (gpioW (some (.write 51#7 v)) g) y1 y2 := rfl
/-- A write to address 57. -/
theorem w_57 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 57#7 v =
    mk (postM (opFor 0 (some (.write 57#7 v))) s0) (postM (opFor 1 (some (.write 57#7 v))) s1) (postM (opFor 2 (some (.write 57#7 v))) s2) (cfgW 0 (some (.write 57#7 v)) c0) (cfgW 1 (some (.write 57#7 v)) c1)
      (cfgW 2 (some (.write 57#7 v)) c2) im (enW (some (.write 57#7 v)) en) { sh with irq := irqW (some (.write 57#7 v)) sh.irq } (gpioW (some (.write 57#7 v)) g) y1 y2 := rfl
/-- A write to address 63. -/
theorem w_63 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 63#7 v =
    mk (postM (opFor 0 (some (.write 63#7 v))) s0) (postM (opFor 1 (some (.write 63#7 v))) s1) (postM (opFor 2 (some (.write 63#7 v))) s2) (cfgW 0 (some (.write 63#7 v)) c0) (cfgW 1 (some (.write 63#7 v)) c1)
      (cfgW 2 (some (.write 63#7 v)) c2) im (enW (some (.write 63#7 v)) en) { sh with irq := irqW (some (.write 63#7 v)) sh.irq } (gpioW (some (.write 63#7 v)) g) y1 y2 := rfl

end Rtl.Chip
