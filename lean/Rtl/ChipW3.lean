import Rtl.ChipA
set_option linter.all false

/-!
# What a write by the host does, address by address (4 of 6)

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

/-- A write to address 4. -/
theorem w_4 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 4#7 v =
    mk (postM (opFor 0 (some (.write 4#7 v))) s0) (postM (opFor 1 (some (.write 4#7 v))) s1) (postM (opFor 2 (some (.write 4#7 v))) s2) (cfgW 0 (some (.write 4#7 v)) c0) (cfgW 1 (some (.write 4#7 v)) c1)
      (cfgW 2 (some (.write 4#7 v)) c2) im (enW (some (.write 4#7 v)) en) { sh with irq := irqW (some (.write 4#7 v)) sh.irq } (gpioW (some (.write 4#7 v)) g) y1 y2 := rfl
/-- A write to address 10. -/
theorem w_10 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 10#7 v =
    mk (postM (opFor 0 (some (.write 10#7 v))) s0) (postM (opFor 1 (some (.write 10#7 v))) s1) (postM (opFor 2 (some (.write 10#7 v))) s2) (cfgW 0 (some (.write 10#7 v)) c0) (cfgW 1 (some (.write 10#7 v)) c1)
      (cfgW 2 (some (.write 10#7 v)) c2) im (enW (some (.write 10#7 v)) en) { sh with irq := irqW (some (.write 10#7 v)) sh.irq } (gpioW (some (.write 10#7 v)) g) y1 y2 := rfl
/-- A write to address 16. -/
theorem w_16 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 16#7 v =
    mk (postM (opFor 0 (some (.write 16#7 v))) s0) (postM (opFor 1 (some (.write 16#7 v))) s1) (postM (opFor 2 (some (.write 16#7 v))) s2) (cfgW 0 (some (.write 16#7 v)) c0) (cfgW 1 (some (.write 16#7 v)) c1)
      (cfgW 2 (some (.write 16#7 v)) c2) im (enW (some (.write 16#7 v)) en) { sh with irq := irqW (some (.write 16#7 v)) sh.irq } (gpioW (some (.write 16#7 v)) g) y1 y2 := by
  show (if s0.tx.isFull then _ else _ : ChipState) = mk (if s0.tx.isFull then _ else _) _ _ _ _ _ _ _ _ _ _ _
  split <;> rfl
/-- A write to address 22. -/
theorem w_22 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 22#7 v =
    mk (postM (opFor 0 (some (.write 22#7 v))) s0) (postM (opFor 1 (some (.write 22#7 v))) s1) (postM (opFor 2 (some (.write 22#7 v))) s2) (cfgW 0 (some (.write 22#7 v)) c0) (cfgW 1 (some (.write 22#7 v)) c1)
      (cfgW 2 (some (.write 22#7 v)) c2) im (enW (some (.write 22#7 v)) en) { sh with irq := irqW (some (.write 22#7 v)) sh.irq } (gpioW (some (.write 22#7 v)) g) y1 y2 := rfl
/-- A write to address 28. -/
theorem w_28 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 28#7 v =
    mk (postM (opFor 0 (some (.write 28#7 v))) s0) (postM (opFor 1 (some (.write 28#7 v))) s1) (postM (opFor 2 (some (.write 28#7 v))) s2) (cfgW 0 (some (.write 28#7 v)) c0) (cfgW 1 (some (.write 28#7 v)) c1)
      (cfgW 2 (some (.write 28#7 v)) c2) im (enW (some (.write 28#7 v)) en) { sh with irq := irqW (some (.write 28#7 v)) sh.irq } (gpioW (some (.write 28#7 v)) g) y1 y2 := rfl
/-- A write to address 34. -/
theorem w_34 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 34#7 v =
    mk (postM (opFor 0 (some (.write 34#7 v))) s0) (postM (opFor 1 (some (.write 34#7 v))) s1) (postM (opFor 2 (some (.write 34#7 v))) s2) (cfgW 0 (some (.write 34#7 v)) c0) (cfgW 1 (some (.write 34#7 v)) c1)
      (cfgW 2 (some (.write 34#7 v)) c2) im (enW (some (.write 34#7 v)) en) { sh with irq := irqW (some (.write 34#7 v)) sh.irq } (gpioW (some (.write 34#7 v)) g) y1 y2 := rfl
/-- A write to address 40. -/
theorem w_40 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 40#7 v =
    mk (postM (opFor 0 (some (.write 40#7 v))) s0) (postM (opFor 1 (some (.write 40#7 v))) s1) (postM (opFor 2 (some (.write 40#7 v))) s2) (cfgW 0 (some (.write 40#7 v)) c0) (cfgW 1 (some (.write 40#7 v)) c1)
      (cfgW 2 (some (.write 40#7 v)) c2) im (enW (some (.write 40#7 v)) en) { sh with irq := irqW (some (.write 40#7 v)) sh.irq } (gpioW (some (.write 40#7 v)) g) y1 y2 := rfl
/-- A write to address 46. -/
theorem w_46 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 46#7 v =
    mk (postM (opFor 0 (some (.write 46#7 v))) s0) (postM (opFor 1 (some (.write 46#7 v))) s1) (postM (opFor 2 (some (.write 46#7 v))) s2) (cfgW 0 (some (.write 46#7 v)) c0) (cfgW 1 (some (.write 46#7 v)) c1)
      (cfgW 2 (some (.write 46#7 v)) c2) im (enW (some (.write 46#7 v)) en) { sh with irq := irqW (some (.write 46#7 v)) sh.irq } (gpioW (some (.write 46#7 v)) g) y1 y2 := rfl
/-- A write to address 52. -/
theorem w_52 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 52#7 v =
    mk (postM (opFor 0 (some (.write 52#7 v))) s0) (postM (opFor 1 (some (.write 52#7 v))) s1) (postM (opFor 2 (some (.write 52#7 v))) s2) (cfgW 0 (some (.write 52#7 v)) c0) (cfgW 1 (some (.write 52#7 v)) c1)
      (cfgW 2 (some (.write 52#7 v)) c2) im (enW (some (.write 52#7 v)) en) { sh with irq := irqW (some (.write 52#7 v)) sh.irq } (gpioW (some (.write 52#7 v)) g) y1 y2 := rfl
/-- A write to address 58. -/
theorem w_58 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 58#7 v =
    mk (postM (opFor 0 (some (.write 58#7 v))) s0) (postM (opFor 1 (some (.write 58#7 v))) s1) (postM (opFor 2 (some (.write 58#7 v))) s2) (cfgW 0 (some (.write 58#7 v)) c0) (cfgW 1 (some (.write 58#7 v)) c1)
      (cfgW 2 (some (.write 58#7 v)) c2) im (enW (some (.write 58#7 v)) en) { sh with irq := irqW (some (.write 58#7 v)) sh.irq } (gpioW (some (.write 58#7 v)) g) y1 y2 := rfl

end Rtl.Chip
