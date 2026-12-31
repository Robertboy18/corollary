import Corollary.Scenario
import Corollary.Programs.Nec

/-!
# Simulating NEC

Two infrared frames with different commands arrive at the receiver, at divider 4 and with 42 clocks
per burst period. That is the same 10.5 execution cycles per period as with the default divider at
25 MHz, only much faster. The host reads one word after each.
-/

namespace Corollary

open Programs

/-- The frame with the word `w` on `pin`, with `period` clocks per burst period. -/
def necFrame (start period : Nat) (w : Word) (pin : Nat := necPin) : List (Nat × BitVec 20) :=
  pinRuns pin start ((necRuns w).map fun (level, n) => (level, n * period))

/-- How long the frame is, in burst periods. -/
def necFrameLen (w : Word) : Nat := (necRuns w).foldl (fun n r => n + r.2) 0

/-- Two frames, one word each. -/
def scNecRx : Scenario :=
  let div := 4
  let period := necPeriod div
  let (ops, t) := loadFirmware necSm (necRx div) none 400 writeGap
  let ops := ops ++ [enableOp (1 <<< necSm) t]
  let w1 := necWord 0x04 0x08
  let w2 := necWord 0x04 0xF7
  let t1 := t + writeGap
  let t2 := t1 + (necFrameLen w1 + 8) * period
  let t3 := t2 + (necFrameLen w2 + 8) * period
  { name := "nec_rx", cycles := t3 + 2 * hostGap
    host := ops ++ [(t2 - 100, .read (Reg.rxf necSm)), (t3, .read (Reg.rxf necSm)),
                    (t3 + hostGap, .read Reg.fstat)]
    env := .stimulus ([(0, BitVec.allOnes 20)] ++ necFrame t1 period w1 ++ necFrame t2 period w2) }

/-- The scenarios of this file, for `corollary emit`. -/
def necScenarios : List Scenario := [scNecRx]

end Corollary
