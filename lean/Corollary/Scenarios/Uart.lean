import Corollary.Scenario
import Corollary.Programs.Uart

/-!
# Simulating UART

Four bytes sent, four frames received (the last one broken), and both at once on two machines. The
model's result for each is a file in `scenarios/`, and the Verilog has to do the same in every
clock.
-/

namespace Corollary

/-- Sends four bytes with the transmitter on machine 0. -/
def scUartTx : Scenario :=
  let fw := Programs.uartTx 3
  let (ops, t) := loadFirmware 0 fw none 400 hostGap
  let ops := ops ++ [enableOp 1 t]
  let t := t + hostGap
  let bytes : List Word := [0x55, 0xA3, 0x00, 0xFF]
  let pushes := bytes.zipIdx.map fun (b, i) => (t + i * hostGap, HostOp.write (Reg.txf 0) b)
  let t := t + 4 * hostGap + 4 * 10 * 8 * 3 + 200
  { name := "uart_tx", cycles := t + hostGap, host := ops ++ pushes ++ [(t, .read Reg.fstat)],
    env := .stimulus [(0, BitVec.allOnes 20)] }

/-- The byte `b` as a frame on `pin` (the receiver's by default), with `bitCycles` clocks per bit.
With `stopOk := false` the stop bit is low, which is an error. The other pads stay high. -/
def uartFrame (start bitCycles : Nat) (b : BitVec 8) (stopOk : Bool := true)
    (pin : Nat := Programs.uartRxPin) : List (Nat × BitVec 20) :=
  pinRuns pin start
    ([(false, bitCycles)] ++ (List.range 8).map (fun i => (b.getLsbD i, bitCycles)) ++
      [(stopOk, bitCycles)])

/-- Receives three good bytes and one with a bad stop bit on machine 1. -/
def scUartRx : Scenario :=
  let fw := Programs.uartRx 3
  let (ops, t) := loadFirmware 1 fw none 400 hostGap
  let ops := ops ++ [enableOp 2 t]
  let t := t + hostGap
  let bitCycles := 8 * 3
  let frameLen := 11 * bitCycles
  let frames :=
    uartFrame t bitCycles 0x5A ++ uartFrame (t + frameLen) bitCycles 0x00 ++
    uartFrame (t + 2 * frameLen) bitCycles 0xFF ++
    uartFrame (t + 3 * frameLen) bitCycles 0x81 (stopOk := false)
  let t := t + 4 * frameLen + 2 * bitCycles
  let reads := [(t, HostOp.read (Reg.rxf 1)), (t + hostGap, .read (Reg.rxf 1)),
                (t + 2 * hostGap, .read (Reg.rxf 1)), (t + 3 * hostGap, .read Reg.fstat),
                (t + 4 * hostGap, .read Reg.irq)]
  { name := "uart_rx", cycles := t + 5 * hostGap + 10, host := ops ++ reads,
    env := .stimulus ([(0, BitVec.allOnes 20)] ++ frames) }

/-- Transmitter on machine 0 and receiver on machine 1 at the same time, the receiver loaded above
the transmitter. Two bytes go out on TX while two frames come in on RX, the first of them starting
in the middle of the first byte that goes out. -/
def scUartDuplex : Scenario :=
  let tx := Programs.uartTx 3
  let (ops0, t0) := loadFirmware Programs.uartTxSm tx none 400 writeGap
  let (ops1, t) := loadFirmware Programs.uartRxSm ((Programs.uartRx 3).at tx.words.length) none t0 writeGap
  let ops := ops0 ++ ops1 ++ [enableOp ((1 <<< Programs.uartTxSm) ||| (1 <<< Programs.uartRxSm)) t]
  let t := t + writeGap
  let pushes := [(t, HostOp.write (Reg.txf Programs.uartTxSm) 0x3C),
                 (t + writeGap, .write (Reg.txf Programs.uartTxSm) 0xA5)]
  let bitCycles := 8 * 3
  let frameLen := 11 * bitCycles
  let start := t + 5 * bitCycles
  let frames := uartFrame start bitCycles 0x96 ++ uartFrame (start + frameLen) bitCycles 0x01
  let t := start + 2 * frameLen + 2 * bitCycles
  let reads := [(t, HostOp.read (Reg.rxf Programs.uartRxSm)), (t + hostGap, .read (Reg.rxf Programs.uartRxSm)),
                (t + 2 * hostGap, .read Reg.fstat)]
  { name := "uart_duplex", cycles := t + 3 * hostGap + 10, host := ops ++ pushes ++ reads,
    env := .stimulus ([(0, BitVec.allOnes 20)] ++ frames) }

/-- The scenarios of this file, for `corollary emit`. -/
def uartScenarios : List Scenario := [scUartTx, scUartRx, scUartDuplex]

end Corollary
