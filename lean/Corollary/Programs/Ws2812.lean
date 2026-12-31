import Corollary.Programs

/-!
# Driving WS2812 LEDs

These are the colour LEDs that come on strips, each with a tiny controller inside. They hang on a
single data wire, and there is no clock: every bit starts with the line going high, and how long it
stays high says whether it's a 1 or a 0. Each LED takes the first 24 bits that it sees and passes on
the rest.

The driver is the well-known PIO program, four instructions long: `ws2812` of the RP2040 PIO
examples at their tag sdk-1.5.1 (Copyright (c) 2020 Raspberry Pi (Trading) Ltd., BSD-3-Clause, see
`THIRD_PARTY_NOTICES.md`).
-/

namespace Corollary.Programs

open Corollary.Asm

/-! ## The driver

A bit takes ten execution cycles: high for two, then high (for a 1) or low (for a 0) for five, then
low for three. A colour has 24 bits, green, red and blue, each with the highest bit first, at the
top of the FIFO word. -/

/-- The data wire, GPIO 7. -/
def ws2812Pin : Nat := 7
/-- The machine that the driver runs on in the scenarios and proofs. -/
def ws2812Sm : Nat := 1

/-- The driver's program. The line is the side-set pin, so each instruction sets it on the way. -/
def ws2812Program : Program :=
  { name := "ws2812", sidesetCount := 1
    lines :=
      [ { label := some "bitloop", stmt := .out .x 1, side := some 0, delay := 2 }
      , { stmt := .jmp .notX "do_zero", side := some 1, delay := 1 }
      , { stmt := .jmp .always "bitloop", side := some 1, delay := 4 }
      , { label := some "do_zero", stmt := .nop, side := some 0, delay := 4 } ] }

/-- The driver at `10 * div` clocks per bit. -/
def ws2812 (div : Nat) : Firmware :=
  { program := ws2812Program
    config := withWrap ws2812Program
      { clkdiv := BitVec.ofNat 16 div
        shift := { outShiftRight := false, autopull := true, pullThresh := 24 }
        pins := { sidesetBase := BitVec.ofNat 5 ws2812Pin, sidesetCount := 1
                  setBase := BitVec.ofNat 5 ws2812Pin, setCount := 1 } }
    init := [ .set .pins 0, .set .pindirs 1 ]
    pins := [("data", ws2812Pin)] }

/-- The FIFO word for a colour. -/
def ws2812Word (g r b : BitVec 8) : Word :=
  (g.setWidth 32 <<< 24) ||| (r.setWidth 32 <<< 16) ||| (b.setWidth 32 <<< 8)

/-- The driver assembles. -/
theorem ws2812_assembles : (ws2812 1).assembles = true := by decide

/-- The WS2812 firmware that `corollary emit` writes. -/
def ws2812All : List (String × Firmware) := [("ws2812", ws2812 1)]

end Corollary.Programs
