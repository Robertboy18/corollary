import Corollary.Programs

/-!
# Receiving NEC remote commands

Many remote controls send this code. The light flickers at 38 kHz in bursts, and the length of the
gap after a burst says whether the bit is a 0 or a 1. A receiver module takes the flicker out, so
what we see is a pin that is low during a burst and high in a gap.

The program is `nec_receive` of the RP2040 PIO examples, word for word. Its file there has a
copyright line of its own: Copyright (c) 2021 mjcross, BSD-3-Clause (see `THIRD_PARTY_NOTICES.md`).

A frame starts with a sync burst that is 16 burst periods long and a gap of 8. Then come 32 bits,
each a burst of one period and a gap of one period for a 0 or three for a 1, and a last burst. One
period is 562.5 us.

The program times each burst. One that outlasts 30 passes of its loop is the sync burst and clears
the ISR. After a shorter one it waits 15 execution cycles and samples the pin: if the next burst has
started it was a 0, and if not a 1. Two cycles later it waits for the next burst. Bits come in from
the top, so the word that is pushed after the last one has the four bytes in the order in which they
were sent, the first at the bottom: address, inverted address, command, inverted command
(`necWord`).

It was written for ten execution cycles per period, and at exactly that rate it has no margin for a
sender that is a bit fast. It looks for the burst after a 0 between 18 and 20 cycles after the last
burst ended, and at 20 that burst is over (`nec_rx_no_margin` in `Corollary.Proofs.Nec`). So our
default divider runs the machine 5 % faster, at 10.5 execution cycles per period: 1339 at 25 MHz
instead of 1406.
-/

namespace Corollary.Programs

open Corollary.Asm

/-- The default pin, GPIO 15 (`ui_in[3]`). -/
def necPin : Nat := 15
/-- The machine that the receiver runs on in the scenarios and proofs. -/
def necSm : Nat := 0
/-- The divider for a core clock of 25 MHz: 562.5 us are then 10.5 execution cycles of 53.56 us. -/
def necDiv : Nat := 1339
/-- Core clocks per burst period at divider `div`, if a period is 10.5 execution cycles. -/
def necPeriod (div : Nat) : Nat := 21 * div / 2

/-- Times each burst, and looks at the pin one and a half periods after it. -/
def necRxProgram : Program :=
  { name := "nec_rx"
    lines :=
      [ { label := some "next_burst", stmt := .set .x 30 }
      , { stmt := .wait false .pin 0 }                                   -- a burst starts
      , { label := some "burst_loop", stmt := .jmp .pin "data_bit" }     -- it ended: a data burst
      , { stmt := .jmp .decX "burst_loop" }
      , { stmt := .mov .isr .none .null }                                -- the sync burst
      , { stmt := .wait true .pin 0 }
      , { stmt := .jmp .always "next_burst" }
      , { label := some "data_bit", stmt := .nop, delay := 14 }          -- one and a half periods
      , { stmt := .in_ .pins 1 } ] }

/-- The receiver on `pin`. -/
def necRx (div : Nat) (pin : Nat := necPin) : Firmware :=
  { program := necRxProgram
    config := withWrap necRxProgram
      { clkdiv := BitVec.ofNat 16 div
        exec := { jmpPin := BitVec.ofNat 5 pin }
        shift := { inShiftRight := true, autopush := true, pushThresh := 0 }
        -- no OUT, SET or side-set pins, so the machine can't drive anything
        pins := { inBase := BitVec.ofNat 5 pin, setCount := 0 } }
    pins := [("ir", pin)] }

/-- The word that the receiver pushes for an address and a command. -/
def necWord (addr cmd : BitVec 8) : Word := (~~~cmd) ++ cmd ++ (~~~addr) ++ addr

/-- What the receiver module puts on the pin for one frame, as lengths in burst periods: low for a
burst, high for a gap, with the lowest bit of `w` first. -/
def necRuns (w : Word) : List (Bool × Nat) :=
  [(false, 16), (true, 8)] ++
    (lsbBits w).flatMap (fun b => [(false, 1), (true, if b then 3 else 1)]) ++ [(false, 1)]

/-- The receiver assembles. -/
theorem necRx_assembles : (necRx 1).assembles = true := by decide

/-- The NEC firmware that `corollary emit` writes. -/
def necAll : List (String × Firmware) := [("nec_rx", necRx necDiv)]

end Corollary.Programs
