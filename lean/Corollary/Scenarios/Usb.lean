import Corollary.Scenario
import Corollary.Programs.Usb

/-!
# Simulating USB

The chip sends a packet to itself. The transmitter is on machine 0, the edge detector on machine 1
and the NRZI decoder on machine 2, and wires go from the transmitter's D+ and D- (pins 5 and 6) to
the receiver's (pins 15 and 16). D+ has a pull-down and D- a pull-up, so the line rests at J while
nobody drives it. There are two packets: DATA0 with the payload `12 34`, and DATA1 with `FF FF`,
which needs five stuffed bits.

For each packet the host turns the transmitter off, fills its queue, executes its `start`
instruction and turns it on. When the packet is over, the host reads from SMn_ADDR how many bits are
left in the decoder's ISR, executes a `push` on the decoder, takes its words and reads the interrupt
flags. Then it clears the flags and puts the decoder back to its start (X cleared, back to `set_y`),
and with that the edge detector is ready for the next packet too.
-/

namespace Corollary

open Programs

/-- What the host does for one packet. The two machines of the receiver stay on the whole time. -/
def usbPacketActs (pid : BitVec 4) (payload : List (BitVec 8)) : List HostAct :=
  let words := usbDataTxWords pid payload
  let bits := (usbDataPacketBits pid payload).length
  let syms := (usbDataSymbols pid payload).length
  [HostAct.w Reg.ctrl ((1 <<< usbEdgeSm) ||| (1 <<< usbDecSm))] ++
    words.map (HostAct.w (Reg.txf usbTxSm)) ++
    [ .w (Reg.smInstr usbTxSm) (Reg.instrWord (.jmp .always (BitVec.ofNat 5 (usbTxOrigin + 4)))),
      .w Reg.ctrl ((1 <<< usbTxSm) ||| (1 <<< usbEdgeSm) ||| (1 <<< usbDecSm)),
      .pause (usbBitCycles * (syms + 4) + 200),
      .r (Reg.smAddr usbDecSm),
      .w (Reg.smInstr usbDecSm) (Reg.instrWord (.push false false 0)), .r Reg.flevel ] ++
    (List.range ((bits + 1) / 32 + 1)).map (fun _ => HostAct.r (Reg.rxf usbDecSm)) ++
    [ .r Reg.irq, .w Reg.irq 0x0D,
      .w (Reg.smInstr usbDecSm) (Reg.instrWord (.set .x 0)),
      .w (Reg.smInstr usbDecSm) (Reg.instrWord (.jmp .always (BitVec.ofNat 5 usbDecOrigin))) ]

/-- Two packets from the transmitter to the receiver. -/
def scUsb : Scenario :=
  let (ops0, t0) := loadFirmware usbTxSm (usbTx.at usbTxOrigin) none 400 writeGap
  let (ops1, t1) := loadFirmware usbEdgeSm (usbEdge.at usbEdgeOrigin) none t0 writeGap
  let (ops2, t2) := loadFirmware usbDecSm (usbDec.at usbDecOrigin) none t1 writeGap
  let acts := usbPacketActs usbPidData0 [0x12, 0x34] ++ usbPacketActs usbPidData1 [0xFF, 0xFF]
  let (ops3, t) := schedule t2 acts
  { name := "usb", cycles := t + hostGap, host := ops0 ++ ops1 ++ ops2 ++ ops3,
    env := .loopbackPulled [(usbTxDp, usbRxDp), (usbTxDm, usbRxDm)] [usbTxDp] }

/-- The scenarios of this file, for `corollary emit`. -/
def usbScenarios : List Scenario := [scUsb]

end Corollary
