import Corollary.Scenario
import Corollary.Programs.Ps2

/-!
# Simulating PS/2

Three frames from a keyboard, one with a wrong parity bit. The receiver hands over all eleven bits,
so the host sees the mistake.
-/

namespace Corollary

/-- The byte `b` as a frame on the data and clock pads: eleven times, the data is set while the
clock is high, and then the clock is low for `half` clocks and high for `half` clocks. The parity is
odd unless `badParity`. -/
def ps2Frame (start half : Nat) (b : BitVec 8) (badParity : Bool := false) : List (Nat × BitVec 20) :=
  let ones := (List.range 8).foldl (fun n i => n + (if b.getLsbD i then 1 else 0)) 0
  let parity := (ones % 2 = 0) != badParity      -- odd parity: a 1 if the data has an even number of ones
  let bits : List Bool := [false] ++ (List.range 8).map (fun i => b.getLsbD i) ++ [parity, true]
  let others : BitVec 20 := BitVec.allOnes 20 &&& ~~~(((1 : BitVec 20) <<< Programs.ps2Data) ||| ((1 : BitVec 20) <<< Programs.ps2Clk))
  let lvl (d c : Bool) : BitVec 20 :=
    others ||| (if d then (1 : BitVec 20) <<< Programs.ps2Data else 0) ||| (if c then (1 : BitVec 20) <<< Programs.ps2Clk else 0)
  (bits.zipIdx.flatMap fun (d, i) =>
    [(start + i * 2 * half, lvl d true), (start + i * 2 * half + half, lvl d false)]) ++
  [(start + 22 * half, lvl true true)]

/-- Three frames, the last with wrong parity, received on machine 1. -/
def scPs2 : Scenario :=
  let fw := Programs.ps2Rx 2
  let sm := Programs.ps2Sm
  let (ops, t) := loadFirmware sm fw none 400 writeGap
  let ops := ops ++ [enableOp (1 <<< sm) t]
  let t := t + writeGap
  let half := 40
  let frameLen := 24 * half
  let frames := ps2Frame t half 0x1C ++ ps2Frame (t + frameLen) half 0xF0 ++
                ps2Frame (t + 2 * frameLen) half 0x55 (badParity := true)
  let t := t + 3 * frameLen + 100
  let reads := [(t, HostOp.read (Reg.rxf sm)), (t + hostGap, .read (Reg.rxf sm)),
                (t + 2 * hostGap, .read (Reg.rxf sm)), (t + 3 * hostGap, .read Reg.fstat)]
  { name := "ps2_rx", cycles := t + 4 * hostGap + 10, host := ops ++ reads,
    env := .stimulus ([(0, BitVec.allOnes 20)] ++ frames) }

/-- The scenarios of this file, for `corollary emit`. -/
def ps2Scenarios : List Scenario := [scPs2]

end Corollary
