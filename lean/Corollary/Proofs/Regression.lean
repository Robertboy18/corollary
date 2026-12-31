import Corollary.SM

/-!
# Priority and other single-cycle checks

A program rarely runs into these corners of the RP2040, which makes them easy to get wrong: who wins
if `set` and side-set write the same pin at once, whether an instruction from `mov exec` waits for
the delay of the `mov`, what `pull` does when autopull has filled the register already. Each theorem
runs one instruction from one given state with the model and says what comes out. They are examples
and not statements about every state. `Corollary.Scenarios.Regression` asks the Verilog the same
kind of question.
-/

namespace Corollary

/-- One execution cycle of a machine that finds the instruction `i` at every address, with all pins
low. -/
private def tickWord (cfg : SMConfig) (s : SMState) (i : Instr) : SMState × Shared :=
  SM.tick cfg 0 { pinsIn := 0, imem := fun _ => encode i } {} s

/-- If `set pins` and side-set write the same pin in the same cycle, side-set wins. -/
theorem sideset_has_priority :
    (tickWord { pins := { setCount := 1, sidesetCount := 1 } } {}
      { ds := 0, op := .set .pins 1 }).2.pinsOut = 0 := by decide

/-- `mov exec` hands over an instruction to execute, and the delay of the `mov` itself doesn't
count: the new instruction runs in the very next cycle. -/
theorem mov_exec_ignores_outer_delay :
    let s := (tickWord {} { x := 0xE001 } { ds := 31, op := .mov .exec .none .x }).1
    (s.delay, s.execPending) = (0, some 0xE001) := by decide

/-- `out exec` hands over an instruction to execute too, and the delay of the `out` itself doesn't
count: the new instruction runs in the very next cycle. -/
theorem out_exec_ignores_outer_delay :
    let s := (tickWord { shift := { outShiftRight := false } } { osr := 0xE0010000, osrCnt := 0 }
      { ds := 31, op := .out .exec 16 }).1
    (s.delay, s.execPending) = (0, some 0xE001) := by decide

/-- With autopull on, a `pull` leaves the output shift register alone while there's still something
in it, and takes no word from the FIFO. -/
theorem pull_autopull_fence :
    let s := (tickWord { shift := { autopull := true } }
      { osr := 0xA, osrCnt := 0, tx := { data := [0xB] } }
      { ds := 0, op := .pull false true 0 }).1
    (s.osr, s.tx.data) = (0xA, [0xB]) := by decide

/-- A machine that has to wait because autopull finds no word, or autopush finds no room, sets the
same flags for the host as one that waits at a `pull` or a `push`. -/
theorem automatic_fifo_stall_flags :
    let tx := (tickWord { shift := { autopull := true } } {}
      { ds := 0, op := .out .null 1 }).1
    let rx := (tickWord { shift := { autopush := true, pushThresh := 1 } }
      { rx := { data := [1, 2, 3, 4] } } { ds := 0, op := .in_ .null 1 }).1
    (tx.stalled, tx.txStall, rx.stalled, rx.rxStall) = (true, true, true, true) := by decide

end Corollary
