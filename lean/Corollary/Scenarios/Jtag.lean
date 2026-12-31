import Corollary.Scenario
import Corollary.Programs.Jtag

/-!
# Simulating JTAG

Two words are shifted out, and a wire from TDI to TDO brings the bits straight back.
-/

namespace Corollary

/-- The shifter on machine 0 with TDI wired to TDO. -/
def scJtag : Scenario :=
  let fw := Programs.jtag 2
  let sm := Programs.jtagSm
  let (ops, t) := loadFirmware sm fw none 400 writeGap
  let ops := ops ++ [enableOp (1 <<< sm) t]
  let t := t + writeGap
  let words := [Programs.jtagWord 0x0F 0xA5, Programs.jtagWord 0xF0 0x3C]
  let pushes := words.zipIdx.map fun (w, i) => (t + i * writeGap, HostOp.write (Reg.txf sm) w)
  let t := t + 2 * writeGap + 2 * 8 * 4 * 2 + 100
  let reads := [(t, HostOp.read (Reg.rxf sm)), (t + hostGap, .read (Reg.rxf sm)), (t + 2 * hostGap, .read Reg.fstat)]
  { name := "jtag", cycles := t + 3 * hostGap + 10, host := ops ++ pushes ++ reads,
    env := .loopback [(Programs.jtagTdi, Programs.jtagTdo)] }

/-- The scenarios of this file, for `corollary emit`. -/
def jtagScenarios : List Scenario := [scJtag]

end Corollary
