import Corollary.Programs

/-!
# Reading a PS/2 keyboard

A PS/2 keyboard or mouse sends its data on one wire and a clock on another, and the device drives
both. We take the data at each falling edge of the clock. A frame has eleven bits: a start bit (0),
eight data bits with the lowest first, a parity bit that makes the number of ones odd, and a stop
bit (1).

Three instructions are enough for this. The machine hands all eleven bits to the host as one word,
and the host checks the parity and the frame.
-/

namespace Corollary.Programs

open Corollary.Asm

/-! ## The receiver -/

/-- The data line, `ui_in[3]`. -/
def ps2Data : Nat := 15
/-- The clock line, `ui_in[4]`. -/
def ps2Clk : Nat := 16
/-- The machine that the receiver runs on in the scenarios and proofs. -/
def ps2Sm : Nat := 1

/-- Wait for the clock to be high, wait for it to fall, take a bit. -/
def ps2RxProgram : Program :=
  { name := "ps2_rx"
    lines :=
      [ { stmt := .wait true .pin 1 }
      , { stmt := .wait false .pin 1 }
      , { stmt := .in_ .pins 1 } ] }

/-- The receiver. The bits are shifted in from the top, so in the word that the host gets, the start
bit is bit 21, the data bits are 29:22 (the lowest one at 22), the parity is bit 30 and the stop bit
is bit 31. -/
def ps2Rx (div : Nat) : Firmware :=
  { program := ps2RxProgram
    config := withWrap ps2RxProgram
      { clkdiv := BitVec.ofNat 16 div
        shift := { inShiftRight := true, autopush := true, pushThresh := 11 }
        pins := { inBase := BitVec.ofNat 5 ps2Data } }
    pins := [("data", ps2Data), ("clk", ps2Clk)] }



/-- The receiver assembles. -/
theorem ps2Rx_assembles : (ps2Rx 1).assembles = true := by decide

/-- The PS/2 firmware that `corollary emit` writes. -/
def ps2All : List (String × Firmware) := [("ps2_rx", ps2Rx 1)]

end Corollary.Programs
