import Corollary.Programs

/-!
# SPI controller and target programs

SPI has a clock (SCK), one data wire in each direction (MOSI from the controller, MISO back to it)
and a select line (CS_n, low while the target is meant). Both sides send at once, one bit per clock.
The four modes differ in two things: whether the clock rests low or high (CPOL), and whether data is
taken at the first or at the second clock edge of a bit (CPHA).

## The controller

`spiProgram` is the controller of the pico-examples for CPHA 0. `spiCpha1Program` is its sibling for
CPHA 1: MOSI changes at the first edge of SCK and MISO is sampled at the second, also in four
execution cycles per bit. CPOL isn't in either program. For CPOL 1 the chip inverts SCK at the pad
(GPIO_OUTINV), as the RP2040 does with its output override, so `spiMode` gets four modes from two
programs.

Its pins are one row of the Tiny Tapeout SPI Pmod, CS_n, MOSI, MISO and SCK next to each other, by
default the bottom row, `uio[4..7]`. The two programs don't know about CS_n, and we keep their words
exactly as pioasm makes them. So CS_n is the machine's SET pin, which neither program uses: loading
leaves it high, and between frames the host selects the target by executing `set pins, 0` on the
machine (`spiSelect`) and lets go of it with `set pins, 1` (`spiDeselect`).

## The target

`spiTargetProgram` is the far end of the wires, a mode 0 target on the bottom Pmod row: CS_n on
GPIO 4, MOSI on 5, MISO on 6 and SCK on 7. While CS_n is high it doesn't drive MISO. When CS_n goes
low it drives MISO, takes the next word from its TX FIFO, puts the top bit on MISO and waits. Each
rising edge of SCK samples MOSI and each falling edge puts the next bit on MISO. After eight bits
the received byte goes to the RX FIFO, right justified, and the next TX word is up. As for the
controller, the host puts a byte to send at the top of the word, `b <<< 24`.

Between bytes the target watches SCK and CS_n at once: a rising edge of SCK starts the next byte,
and a rising CS_n makes it let go of MISO and drop the word it had taken. It only looks at CS_n
between bytes, so a transfer is a whole number of bytes. The FIFOs never hold the target up. With an
empty TX FIFO it sends what is in X (zero, unless the host has put something there), and a byte that
arrives while the RX FIFO is full is lost and sets the RX stall flag.

How fast can it go? At divider 1 the target sees SCK two clocks late, through the input
synchronizer, and puts each bit on MISO four clocks after SCK falls at the pad. The controller has a
synchronizer of its own and reads MISO as it was three clocks before SCK rises. So half a period of
SCK has to be at least seven clocks. For `spi_cpha0` that means divider 4, with SCK at one sixteenth
of the core clock: 1.5625 MHz at 25 MHz. At dividers 2 and 3 the controller looks at MISO before the
target has put the bit there.
-/

namespace Corollary.Programs

open Corollary.Asm

/-! ## The controller, mode 0

Four execution cycles per SCK period. Frames have `bits` bits, the highest one first, and are taken
from the top of the word, so the host pushes `data <<< (32 - bits)`. -/

/-- The first pin of the controller's default Pmod row, the bottom one. -/
def spiRow : Nat := 4
/-- CS_n on the Pmod row that starts at `row`. -/
def spiCsAt (row : Nat) : Nat := row
/-- MOSI on the Pmod row that starts at `row`. -/
def spiMosiAt (row : Nat) : Nat := row + 1
/-- MISO on the Pmod row that starts at `row`. -/
def spiMisoAt (row : Nat) : Nat := row + 2
/-- SCK on the Pmod row that starts at `row`. -/
def spiSckAt (row : Nat) : Nat := row + 3

/-- The controller's CS_n, GPIO 4. -/
def spiCs : Nat := spiCsAt spiRow
/-- The controller's MOSI, GPIO 5. -/
def spiMosi : Nat := spiMosiAt spiRow
/-- The controller's MISO, GPIO 6. -/
def spiMiso : Nat := spiMisoAt spiRow
/-- The controller's SCK, GPIO 7. -/
def spiSck : Nat := spiSckAt spiRow
/-- The machine that the controller runs on in the scenarios and proofs. -/
def spiSm : Nat := 0

/-- Two instructions per bit: put the next bit on MOSI with SCK low, then sample MISO with SCK high. -/
def spiProgram : Program :=
  { name := "spi_cpha0", sidesetCount := 1
    lines :=
      [ { stmt := .out .pins 1, side := some 0, delay := 1 }
      , { stmt := .in_ .pins 1, side := some 1, delay := 1 } ] }

/-- The controller in mode 0, with frames of `bits` bits, SCK at the core clock over `4 * div`, and
its pins on the row that starts at `row`. -/
def spi (div bits : Nat) (row : Nat := spiRow) : Firmware :=
  let pins : PinCtrl :=
    { outBase := BitVec.ofNat 5 (spiMosiAt row), outCount := 1
      inBase := BitVec.ofNat 5 (spiMisoAt row)
      sidesetBase := BitVec.ofNat 5 (spiSckAt row), sidesetCount := 1
      setBase := BitVec.ofNat 5 (spiCsAt row), setCount := 1 }
  { program := spiProgram
    config := withWrap spiProgram
      { clkdiv := BitVec.ofNat 16 div
        shift := { outShiftRight := false, inShiftRight := false
                   autopull := true, autopush := true
                   pullThresh := BitVec.ofNat 5 bits, pushThresh := BitVec.ofNat 5 bits }
        pins := pins }
    -- For these two the SET pins are the whole row: CS_n high, MOSI and SCK low, and the chip
    -- drives all three. MISO is an input.
    init := [ .set .pins 1, .set .pindirs 0b1011 ]
    initPins := some { pins with setCount := 4 }
    pins := [("cs_n", spiCsAt row), ("mosi", spiMosiAt row), ("miso", spiMisoAt row),
             ("sck", spiSckAt row)] }

/-- What the host writes to SMn_INSTR to pull CS_n low: `set pins, 0`. -/
def spiSelect : Word := Reg.instrWord (.set .pins 0)
/-- What the host writes to SMn_INSTR to let CS_n go high again: `set pins, 1`. -/
def spiDeselect : Word := Reg.instrWord (.set .pins 1)

/-- The mode 0 controller assembles. -/
theorem spi_assembles : (spi 1 8).assembles = true := by decide

/-! ## The controller, all modes -/

/-- The `spi_cpha1` of the pico-examples. `mov pins` writes the pins of `out`, so MOSI is the first
OUT pin for both instructions that touch it. -/
def spiCpha1Program : Program :=
  { name := "spi_cpha1", sidesetCount := 1
    lines :=
      [ { stmt := .out .x 1, side := some 0 }
      , { stmt := .mov .pins .none .x, side := some 1, delay := 1 }
      , { stmt := .in_ .pins 1, side := some 0 } ] }

/-- The controller in mode `2 * cpol + cpha`, with the same pins, divider and frame size as `spi`.
Between frames SCK rests at the level `cpol`. -/
def spiMode (cpol cpha : Bool) (div bits : Nat) (row : Nat := spiRow) : Firmware :=
  let fw := spi div bits row
  let fw := if cpha then { fw with program := spiCpha1Program
                                   config := withWrap spiCpha1Program fw.config } else fw
  { fw with outInv := if cpol then 1 <<< spiSckAt row else 0 }

/-! ## The target -/

/-- The target's CS_n. -/
def spiTargetCs : Nat := 4
/-- The target's MOSI. -/
def spiTargetMosi : Nat := 5
/-- The target's MISO. -/
def spiTargetMiso : Nat := 6
/-- The target's SCK. -/
def spiTargetSck : Nat := 7
/-- The machine that the target runs on in the scenarios and proofs. -/
def spiTargetSm : Nat := 1

/-- The target's program. Its `in` pins count from MOSI, so SCK is pin 2 of the group. CS_n is one
below MOSI, which makes it pin 31, and `mov isr, ::pins` turns that into bit 0. -/
def spiTargetProgram : Program :=
  { name := "spi_target"
    wrapTarget := some "idle", wrap := some "release"
    lines :=
      [ { label := some "idle", stmt := .wait false .gpio spiTargetCs }   -- selected
      , { stmt := .set .pindirs 1 }                                       -- drive MISO
      , { label := some "word", stmt := .pull false false }               -- next TX word, or X
      , { stmt := .wait false .pin 2 }                                    -- SCK low
      , { stmt := .out .pins 1 }                                          -- first bit on MISO
      , { label := some "gap", stmt := .jmp .pin "first" }                -- SCK high: go
      , { stmt := .mov .isr .reverse .pins }                              -- CS_n to bit 0
      , { stmt := .in_ .null 31 }                                         -- and nothing else
      , { stmt := .mov .y .none .isr }
      , { stmt := .jmp .notY "gap" }                                      -- still selected
      , { label := some "release", stmt := .set .pindirs 0 }              -- deselected
      , { label := some "first", stmt := .in_ .pins 1 }                   -- sample the first bit
      , { stmt := .set .y 6 }
      , { label := some "bit", stmt := .wait false .pin 2 }               -- falling edge
      , { stmt := .out .pins 1 }                                          -- next bit on MISO
      , { stmt := .wait true .pin 2 }                                     -- rising edge
      , { stmt := .in_ .pins 1 }                                          -- sample MOSI
      , { stmt := .jmp .decY "bit" }
      , { stmt := .push false false }
      , { stmt := .jmp .always "word" } ] }

/-- The target. Its jump pin is SCK, it shifts to the left (highest bit first), and it does its
pulls and pushes itself. -/
def spiTarget (div : Nat) : Firmware :=
  { program := spiTargetProgram
    config := withWrap spiTargetProgram
      { clkdiv := BitVec.ofNat 16 div
        exec := { jmpPin := BitVec.ofNat 5 spiTargetSck }
        shift := { outShiftRight := false, inShiftRight := false }
        pins := { inBase := BitVec.ofNat 5 spiTargetMosi
                  outBase := BitVec.ofNat 5 spiTargetMiso, outCount := 1
                  setBase := BitVec.ofNat 5 spiTargetMiso, setCount := 1 } }
    -- MISO low and released until the controller selects the target
    init := [ .set .pins 0, .set .pindirs 0 ]
    pins := [("cs_n", spiTargetCs), ("mosi", spiTargetMosi), ("miso", spiTargetMiso),
             ("sck", spiTargetSck)] }

/-! ## Both ends on one chip

In the scenario and the theorems the controller talks to the target: `spi_cpha0` on machine 0, the
target on machine 1, both running at the same time and wired together as two chips would be. The
controller is on the top Pmod row, `uio[0..3]`, the target on the bottom row, and each signal is
wired to its place on the other row. The host moves CS_n through the controller's machine
(`spiSelect`, `spiDeselect`). The target sits at address 0 and the controller right above it. -/

/-- The controller's row in this setup, the top one. -/
def spiLinkRow : Nat := 0

/-- The controller on the top row, loaded above the target. -/
def spiLinkController (div : Nat) : Firmware :=
  (spi div 8 spiLinkRow).at spiTargetProgram.lines.length

/-- The wires, as pairs of from and to: SCK, MOSI and CS_n go to the target, MISO comes back. -/
def spiLinkWires : List (Nat × Nat) :=
  [(spiSckAt spiLinkRow, spiTargetSck), (spiMosiAt spiLinkRow, spiTargetMosi),
   (spiCsAt spiLinkRow, spiTargetCs), (spiTargetMiso, spiMisoAt spiLinkRow)]

/-- The CPHA 1 controller assembles. -/
theorem spiCpha1_assembles : (spiMode false true 1 8).assembles = true := by decide
/-- The target assembles. -/
theorem spiTarget_assembles : (spiTarget 1).assembles = true := by decide

/-- The SPI firmware that `corollary emit` writes. -/
def spiAll : List (String × Firmware) :=
  [("spi_cpha0", spi 1 8), ("spi_cpha1", spiMode false true 1 8), ("spi_target", spiTarget 1) ]

end Corollary.Programs
