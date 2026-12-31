import Corollary.Programs

/-!
# Sniffing I2C traffic

One machine that listens to an I2C bus between two other devices and tells the host what they say:
one word for each byte with its acknowledge bit, and a marker for every STOP and every repeated
START. It never drives a pin, so the bus doesn't notice. This one, too, needed no change to the
hardware.

SCL is the first `in` pin and SDA the second, which is also the jump pin. That is the order on the
Tiny Tapeout I2C Pmod: SCL on `uio[2]`, SDA on `uio[3]`, the same pins that `i2c_fast` drives.

At each rising edge of SCL the program takes SDA into X. Then it keeps looking at both lines while
SCL stays high, once every five execution cycles:

* If SCL is low, that clock was a data bit. X goes into the ISR, and the ninth bit pushes the word:
  eight bits of data, the highest first, then the acknowledge bit.
* If SCL is still high and SDA isn't X any more, SDA has moved while SCL was high. That is a STOP
  (SDA rose) or a repeated START (SDA fell). The marker replaces what was in the ISR, so if we
  joined in the middle of a transfer, this is where we get back in step.

SCL is tested before SDA in the same look, so a change of SDA that comes after a falling edge of SCL
is never mistaken for a STOP or START. After a marker the program waits for SCL to go low. The START
after a STOP comes while SCL is still high, so it isn't reported. The STOP has already separated the
two transfers. The machine also starts this way, so the first START on a quiet bus isn't reported
either.

Run it at divider 1. At 25 MHz the looks are then 200 ns apart, and fast mode keeps SCL high for 600
ns after a START and before a STOP. If the RX FIFO is full, a data word waits (the machine misses
clocks, and the RX stall flag says so), but a marker never does.
-/

namespace Corollary.Programs

open Corollary.Asm

/-- SCL, `uio[2]`. -/
def i2cSniffScl : Nat := 2
/-- SDA, `uio[3]`. -/
def i2cSniffSda : Nat := 3
/-- The machine that the sniffer runs on in the scenarios and proofs. -/
def i2cSniffSm : Nat := 0

/-- The sniffer's program, thirteen instructions. -/
def i2cSniffProgram : Program :=
  { name := "i2c_sniff", wrapTarget := some "low", wrap := some "wrap_end"
    lines :=
      [ { label := some "bit", stmt := .in_ .x 1 }                       -- a data bit
      , { label := some "low", stmt := .wait false .pin 0 }              -- SCL low
      , { stmt := .wait true .pin 0 }                                    -- rising edge of SCL
      , { stmt := .set .x 1 }
      , { stmt := .jmp .pin "watch" }                                    -- X = SDA
      , { stmt := .set .x 0 }
      , { label := some "watch", stmt := .mov .osr .invert .pins }       -- both lines, inverted
      , { stmt := .out .y 1 }
      , { stmt := .jmp .decY "bit" }                                     -- SCL fell
      , { stmt := .out .y 1 }
      , { stmt := .jmp .xNeY "watch" }                                   -- SDA as it was
      , { stmt := .mov .isr .invert .y }                                 -- STOP or repeated START
      , { label := some "wrap_end", stmt := .push false false } ] }

/-- The sniffer with SCL on `scl` and SDA on the next pin. It has no pin that it could write. -/
def i2cSniff (div : Nat := 1) (scl : Nat := i2cSniffScl) : Firmware :=
  { program := i2cSniffProgram
    config := withWrap i2cSniffProgram
      { clkdiv := BitVec.ofNat 16 div
        exec := { jmpPin := BitVec.ofNat 5 (scl + 1) }
        shift := { inShiftRight := false, autopush := true, pushThresh := 9
                   outShiftRight := true, autopull := false }
        -- no OUT, SET or side-set pins, so the machine can't drive anything
        pins := { inBase := BitVec.ofNat 5 scl, setCount := 0 } }
    pins := [("scl", scl), ("sda", scl + 1)] }

/-! ## What the words mean -/

/-- What one word of the sniffer says. -/
inductive I2cEvent where
  /-- A byte, and whether it was left without an acknowledge. -/
  | byte (data : BitVec 8) (nak : Bool)
  /-- A repeated START. -/
  | restart
  /-- A STOP. -/
  | stop
  deriving DecidableEq, Repr

/-- The marker for a STOP. -/
def i2cSniffStop : Word := BitVec.allOnes 32
/-- The marker for a repeated START. -/
def i2cSniffRestart : Word := BitVec.allOnes 32 - 1

/-- Decodes a word: one of the two markers, or nine bits, the data and then the acknowledge. -/
def i2cSniffEvent (w : Word) : I2cEvent :=
  if w = i2cSniffStop then .stop
  else if w = i2cSniffRestart then .restart
  else .byte (w.extractLsb' 1 8) (w.getLsbD 0)

/-- The program assembles. -/
theorem i2cSniff_assembles : i2cSniff.assembles = true := by decide

/-- The sniffer as `corollary emit` writes it. -/
def i2cSniffAll : List (String × Firmware) := [("i2c_sniff", i2cSniff)]

end Corollary.Programs
