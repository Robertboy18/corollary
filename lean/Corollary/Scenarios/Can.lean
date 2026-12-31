import Corollary.Scenario
import Corollary.Programs.Can

/-!
# Simulating CAN

Two frames on the bus, with our model of a second node that acknowledges both.
-/

namespace Corollary

/-- Two data frames from machine 0, with one byte and with two, each acknowledged by the other node.
Then the host reads the level of the RX FIFO, the two ACK words (0 means acknowledged) and the debug
flags. -/
def scCan : Scenario :=
  let fw := Programs.canTx Programs.canDiv
  let sm := Programs.canTxSm
  let (ops, t) := loadFirmware sm fw none 400 writeGap
  let ops := ops ++ [enableOp (1 <<< sm) t]
  let t := t + writeGap
  -- a frame of n words has 32 (n - 1) bits, and the next frame's words go in when it is over
  let frameTime (ws : List Word) : Nat :=
    ws.length * writeGap + (ws.length - 1) * 32 * Programs.canBitCycles + 200
  let frame1 := Programs.canWords 0x123 [0xA5]
  let frame2 := Programs.canWords 0x7FF [0x00, 0xFF]
  let pushes1 := frame1.zipIdx.map fun (w, i) => (t + i * writeGap, HostOp.write (Reg.txf sm) w)
  let t := t + frameTime frame1
  let pushes2 := frame2.zipIdx.map fun (w, i) => (t + i * writeGap, HostOp.write (Reg.txf sm) w)
  let t := t + frameTime frame2
  let reads := [(t, HostOp.read Reg.flevel), (t + hostGap, .read (Reg.rxf sm)),
                (t + 2 * hostGap, .read (Reg.rxf sm)), (t + 3 * hostGap, .read Reg.fdebug)]
  { name := "can_tx", cycles := t + 4 * hostGap + 10, host := ops ++ pushes1 ++ pushes2 ++ reads,
    env := .canNode { tx := Programs.canTxPin, rx := Programs.canRxPin,
                      bitCycles := Programs.canBitCycles, samplePoint := Programs.canSamplePoint } }

/-- The scenarios of this file, for `corollary emit`. -/
def canScenarios : List Scenario := [scCan]

end Corollary
