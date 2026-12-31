import Corollary.Scenario
import Corollary.Programs.Edges
import Corollary.Programs.Uart

/-!
# Simulating the edge timer

The UART transmitter on machine 0 at divider 3, and the edge timer on machine 2, loaded above it and
watching its pin. The host sends 0xF0 and reads two words, then sends 0x0F and reads four. They are
the lengths of the pause and of every run of equal bits, and you can read the bit time of 24 clocks
off them without knowing the divider.
-/

namespace Corollary

open Programs

/-- The edge timer measures a UART. -/
def scEdgesUart : Scenario :=
  let tx := uartTx 3
  let (ops0, t0) := loadFirmware uartTxSm tx none 400 writeGap
  let (ops1, t1) := loadFirmware edgesSm ((edges 1 uartTxPin).at tx.words.length) none t0 writeGap
  let timed (n : Nat) : List HostAct := List.replicate n (.r (Reg.rxf edgesSm))
  -- a frame is ten bits of 24 core clocks
  let acts : List HostAct :=
    [ .w Reg.ctrl (BitVec.ofNat 32 ((1 <<< uartTxSm) ||| (1 <<< edgesSm))),
      .w (Reg.txf uartTxSm) 0xF0, .pause 300 ] ++ timed 2 ++
    [ .w (Reg.txf uartTxSm) 0x0F, .pause 300 ] ++ timed 4 ++
    [ .r Reg.fstat, .r Reg.fdebug ]
  let (ops2, t) := schedule t1 acts
  { name := "edges_uart", cycles := t + hostGap, host := ops0 ++ ops1 ++ ops2,
    env := .stimulus [(0, BitVec.allOnes 20)] }

/-- The scenarios of this file, for `corollary emit`. -/
def edgesScenarios : List Scenario := [scEdgesUart]

end Corollary
