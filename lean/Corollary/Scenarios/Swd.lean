import Corollary.Scenario
import Corollary.Programs.Swd

/-!
# Simulating SWD

Two writes and two reads against our model of a debug target.
-/

namespace Corollary

/-- The SWD host on machine 0. A write and a read of the debug port are in the queue before the
machine is turned on. They run back to back and fill the RX FIFO exactly. Then comes a write to an
access port whose data and parity arrive after its request, so the machine has to wait twice in the
data phase, with SWCLK low. Then a read. Every word is read back. -/
def scSwd : Scenario :=
  let fw := Programs.swd 2
  let sm := Programs.swdSm
  let (ops, t) := loadFirmware sm fw none 400 writeGap
  -- a transfer has 54 periods of SWCLK with four execution cycles each, at divider 2, and some room
  let txn := 60 * 4 * 2
  let queued := Programs.swdWrite false 2 0x12345678 ++ Programs.swdRead false 0
  let (ops1, t) := schedule t (queued.map fun w => HostAct.w (Reg.txf sm) w)
  let ops := ops ++ ops1 ++ [enableOp (1 <<< sm) t]
  let t := t + writeGap + 2 * txn
  let acts : List HostAct :=
    List.replicate 4 (HostAct.r (Reg.rxf sm)) ++
    (Programs.swdWrite true 1 0x20000400).map (fun w => HostAct.w (Reg.txf sm) w) ++
    [ .pause txn, .r (Reg.rxf sm) ] ++
    (Programs.swdRead true 3).map (fun w => HostAct.w (Reg.txf sm) w) ++
    [ .pause txn, .r (Reg.rxf sm), .r (Reg.rxf sm), .r (Reg.rxf sm), .r Reg.fstat ]
  let (ops2, t) := schedule t acts
  { name := "swd", cycles := t + 10, host := ops ++ ops2,
    env := .swdTarget { swclk := Programs.swdClk, swdio := Programs.swdIo,
                        readData := [0x2BA01477, 0xE000ED00] } }

/-- The scenarios of this file, for `corollary emit`. -/
def swdScenarios : List Scenario := [scSwd]

end Corollary
