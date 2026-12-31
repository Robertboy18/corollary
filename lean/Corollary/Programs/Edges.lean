import Corollary.Programs

/-!
# Measuring pulse width

At each transition, report the previous level and how long it lasted. The host can reconstruct
the waveform to measure a serial bit time, a remote control pulse or a PWM duty cycle.

We wrote it without touching the hardware. It's just another program. X counts down from all ones
while the pin keeps its level, two execution cycles per count, with one loop for each level.

* A high phase that lasted `k` counts is pushed as `k`.
* A low phase that lasted `k` counts is pushed as the complement of `k`. The counts stay below 2^31,
  so bit 31 says which level the word is about.

From the sample that sees an edge to the first sample of the next loop there are four execution
cycles. So a word with count `k` stands for `2k + 4` execution cycles (`edgeWord`), and the lengths
add up to the time between the samples without any drift. Each edge is reported at most one sample
late, which is two execution cycles. A phase that is shorter than four can be missed. The first word
is about the time since the machine started.

A push never waits. If the host is too slow and the RX FIFO is full, the word is lost, and the RX
stall flag in FDEBUG says so.
-/

namespace Corollary.Programs

open Corollary.Asm

/-- The default pin, GPIO 19 (`ui_in[7]`). -/
def edgesPin : Nat := 19
/-- The machine that the timer runs on in the scenarios and proofs. -/
def edgesSm : Nat := 2

/-- Two loops that count, one while the pin is high and one while it is low, and a push at the end
of each. -/
def edgesProgram : Program :=
  { name := "edges", wrapTarget := some "high", wrap := some "wrap_end"
    lines :=
      [ { label := some "count_high", stmt := .jmp .decX "test_high" }
      , { label := some "high", stmt := .mov .x .invert .null }           -- restart the count
      , { label := some "test_high", stmt := .jmp .pin "count_high" }     -- still high
      , { stmt := .mov .isr .invert .x }                                  -- fell: the count
      , { stmt := .push false false }
      , { stmt := .mov .x .invert .null }
      , { label := some "test_low", stmt := .jmp .pin "rose" }
      , { stmt := .jmp .decX "test_low" }                                 -- still low
      , { label := some "rose", stmt := .mov .isr .none .x }              -- the count, complemented
      , { label := some "wrap_end", stmt := .push false false } ] }

/-- The edge timer on `pin`, which it samples every `2 * div` clocks. -/
def edges (div : Nat) (pin : Nat := edgesPin) : Firmware :=
  { program := edgesProgram
    config := withWrap edgesProgram
      { clkdiv := BitVec.ofNat 16 div
        exec := { jmpPin := BitVec.ofNat 5 pin }
        -- no OUT, SET or side-set pins, so the machine can't drive anything
        pins := { setCount := 0 } }
    pins := [("in", pin)] }

/-- What a word says, for the host: the level, and for how many execution cycles. -/
def edgeWord (w : Word) : Bool × Nat :=
  if w.getLsbD 31 then (false, 2 * (~~~w).toNat + 4) else (true, 2 * w.toNat + 4)

/-- The program assembles. -/
theorem edges_assembles : (edges 1).assembles = true := by decide

/-- The edge timer as `corollary emit` writes it. -/
def edgesAll : List (String × Firmware) := [("edges", edges 1)]

end Corollary.Programs
