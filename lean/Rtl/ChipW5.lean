import Rtl.ChipA
set_option linter.all false

/-!
# What a write by the host does, address by address (6 of 6)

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

/-- A write to address 6. -/
theorem w_6 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 6#7 v =
    mk (postM (opFor 0 (some (.write 6#7 v))) s0) (postM (opFor 1 (some (.write 6#7 v))) s1) (postM (opFor 2 (some (.write 6#7 v))) s2) (cfgW 0 (some (.write 6#7 v)) c0) (cfgW 1 (some (.write 6#7 v)) c1)
      (cfgW 2 (some (.write 6#7 v)) c2) im (enW (some (.write 6#7 v)) en) { sh with irq := irqW (some (.write 6#7 v)) sh.irq } (gpioW (some (.write 6#7 v)) g) y1 y2 := rfl
/-- A write to address 12. -/
theorem w_12 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 12#7 v =
    mk (postM (opFor 0 (some (.write 12#7 v))) s0) (postM (opFor 1 (some (.write 12#7 v))) s1) (postM (opFor 2 (some (.write 12#7 v))) s2) (cfgW 0 (some (.write 12#7 v)) c0) (cfgW 1 (some (.write 12#7 v)) c1)
      (cfgW 2 (some (.write 12#7 v)) c2) im (enW (some (.write 12#7 v)) en) { sh with irq := irqW (some (.write 12#7 v)) sh.irq } (gpioW (some (.write 12#7 v)) g) y1 y2 := rfl
/-- A write to address 18. -/
theorem w_18 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 18#7 v =
    mk (postM (opFor 0 (some (.write 18#7 v))) s0) (postM (opFor 1 (some (.write 18#7 v))) s1) (postM (opFor 2 (some (.write 18#7 v))) s2) (cfgW 0 (some (.write 18#7 v)) c0) (cfgW 1 (some (.write 18#7 v)) c1)
      (cfgW 2 (some (.write 18#7 v)) c2) im (enW (some (.write 18#7 v)) en) { sh with irq := irqW (some (.write 18#7 v)) sh.irq } (gpioW (some (.write 18#7 v)) g) y1 y2 := by
  show (if s2.tx.isFull then _ else _ : ChipState) = mk _ _ (if s2.tx.isFull then _ else _) _ _ _ _ _ _ _ _ _
  split <;> rfl
/-- A write to address 24. -/
theorem w_24 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 24#7 v =
    mk (postM (opFor 0 (some (.write 24#7 v))) s0) (postM (opFor 1 (some (.write 24#7 v))) s1) (postM (opFor 2 (some (.write 24#7 v))) s2) (cfgW 0 (some (.write 24#7 v)) c0) (cfgW 1 (some (.write 24#7 v)) c1)
      (cfgW 2 (some (.write 24#7 v)) c2) im (enW (some (.write 24#7 v)) en) { sh with irq := irqW (some (.write 24#7 v)) sh.irq } (gpioW (some (.write 24#7 v)) g) y1 y2 := rfl
/-- A write to address 30. -/
theorem w_30 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 30#7 v =
    mk (postM (opFor 0 (some (.write 30#7 v))) s0) (postM (opFor 1 (some (.write 30#7 v))) s1) (postM (opFor 2 (some (.write 30#7 v))) s2) (cfgW 0 (some (.write 30#7 v)) c0) (cfgW 1 (some (.write 30#7 v)) c1)
      (cfgW 2 (some (.write 30#7 v)) c2) im (enW (some (.write 30#7 v)) en) { sh with irq := irqW (some (.write 30#7 v)) sh.irq } (gpioW (some (.write 30#7 v)) g) y1 y2 := rfl
/-- A write to address 36. -/
theorem w_36 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 36#7 v =
    mk (postM (opFor 0 (some (.write 36#7 v))) s0) (postM (opFor 1 (some (.write 36#7 v))) s1) (postM (opFor 2 (some (.write 36#7 v))) s2) (cfgW 0 (some (.write 36#7 v)) c0) (cfgW 1 (some (.write 36#7 v)) c1)
      (cfgW 2 (some (.write 36#7 v)) c2) im (enW (some (.write 36#7 v)) en) { sh with irq := irqW (some (.write 36#7 v)) sh.irq } (gpioW (some (.write 36#7 v)) g) y1 y2 := rfl
/-- A write to address 42. -/
theorem w_42 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 42#7 v =
    mk (postM (opFor 0 (some (.write 42#7 v))) s0) (postM (opFor 1 (some (.write 42#7 v))) s1) (postM (opFor 2 (some (.write 42#7 v))) s2) (cfgW 0 (some (.write 42#7 v)) c0) (cfgW 1 (some (.write 42#7 v)) c1)
      (cfgW 2 (some (.write 42#7 v)) c2) im (enW (some (.write 42#7 v)) en) { sh with irq := irqW (some (.write 42#7 v)) sh.irq } (gpioW (some (.write 42#7 v)) g) y1 y2 := rfl
/-- A write to address 48. -/
theorem w_48 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 48#7 v =
    mk (postM (opFor 0 (some (.write 48#7 v))) s0) (postM (opFor 1 (some (.write 48#7 v))) s1) (postM (opFor 2 (some (.write 48#7 v))) s2) (cfgW 0 (some (.write 48#7 v)) c0) (cfgW 1 (some (.write 48#7 v)) c1)
      (cfgW 2 (some (.write 48#7 v)) c2) im (enW (some (.write 48#7 v)) en) { sh with irq := irqW (some (.write 48#7 v)) sh.irq } (gpioW (some (.write 48#7 v)) g) y1 y2 := rfl
/-- A write to address 54. -/
theorem w_54 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 54#7 v =
    mk (postM (opFor 0 (some (.write 54#7 v))) s0) (postM (opFor 1 (some (.write 54#7 v))) s1) (postM (opFor 2 (some (.write 54#7 v))) s2) (cfgW 0 (some (.write 54#7 v)) c0) (cfgW 1 (some (.write 54#7 v)) c1)
      (cfgW 2 (some (.write 54#7 v)) c2) im (enW (some (.write 54#7 v)) en) { sh with irq := irqW (some (.write 54#7 v)) sh.irq } (gpioW (some (.write 54#7 v)) g) y1 y2 := rfl
/-- A write to address 60. -/
theorem w_60 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 60#7 v =
    mk (postM (opFor 0 (some (.write 60#7 v))) s0) (postM (opFor 1 (some (.write 60#7 v))) s1) (postM (opFor 2 (some (.write 60#7 v))) s2) (cfgW 0 (some (.write 60#7 v)) c0) (cfgW 1 (some (.write 60#7 v)) c1)
      (cfgW 2 (some (.write 60#7 v)) c2) im (enW (some (.write 60#7 v)) en) { sh with irq := irqW (some (.write 60#7 v)) sh.irq } (gpioW (some (.write 60#7 v)) g) y1 y2 := rfl

end Rtl.Chip
