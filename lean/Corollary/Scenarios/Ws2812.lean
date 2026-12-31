import Corollary.Scenario
import Corollary.Programs.Ws2812

/-!
# Simulating WS2812

Two colours for two LEDs.
-/

namespace Corollary

/-- Two colour words, sent by machine 1. -/
def scWs2812 : Scenario :=
  let fw := Programs.ws2812 3
  let sm := Programs.ws2812Sm
  let (ops, t) := loadFirmware sm fw none 400 writeGap
  let ops := ops ++ [enableOp (1 <<< sm) t]
  let t := t + writeGap
  let words := [Programs.ws2812Word 0xFF 0x00 0x80, Programs.ws2812Word 0x12 0x34 0x56]
  let pushes := words.zipIdx.map fun (w, i) => (t + i * writeGap, HostOp.write (Reg.txf sm) w)
  let t := t + 2 * writeGap + 2 * 24 * 10 * 3 + 100
  { name := "ws2812", cycles := t + hostGap, host := ops ++ pushes ++ [(t, .read Reg.fstat)],
    env := .stimulus [(0, BitVec.allOnes 20)] }

/-- The scenarios of this file, for `corollary emit`. -/
def ws2812Scenarios : List Scenario := [scWs2812]

end Corollary
