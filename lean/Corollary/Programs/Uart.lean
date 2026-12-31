import Corollary.Programs

/-!
# UART over one wire per direction

UART uses one wire per direction and no clock wire. For 8N1, idle high, send a low start bit,
eight bits least significant first, then a high stop bit. Both ends need the same bit duration.

Transmitter and receiver are the programs of the RP2040 PIO examples (BSD-3-Clause, Raspberry Pi
(Trading) Ltd), with eight execution cycles per bit. The default pins are the top row of the Tiny
Tapeout UART Pmod: TXD on `uio[1]`, RXD on `uio[2]`.
-/

namespace Corollary.Programs

open Corollary.Asm

/-! ## The transmitter

`out` and side-set both write the TX pin: side-set makes the start and stop bits, `out` the data. -/

/-- TXD, GPIO 1. -/
def uartTxPin : Nat := 1
/-- The machine that the transmitter runs on in the scenarios and proofs. -/
def uartTxSm : Nat := 0

/-- Waits for a byte with the line high, pulls the line low for a start bit, and sends eight bits.
Then it waits for the next byte with the line high again, and that is the stop bit. -/
def uartTxProgram : Program :=
  { name := "uart_tx", sidesetCount := 1, sidesetOpt := true
    lines :=
      [ { stmt := .pull false true, side := some 1, delay := 7 }
      , { stmt := .set .x 7, side := some 0, delay := 7 }
      , { label := some "bitloop", stmt := .out .pins 1 }
      , { stmt := .jmp .decX "bitloop", delay := 6 } ] }

/-- The transmitter at `8 * div` clocks per bit. -/
def uartTx (div : Nat) : Firmware :=
  { program := uartTxProgram
    config := withWrap uartTxProgram
      { clkdiv := BitVec.ofNat 16 div
        exec := { sideEn := true }
        shift := { outShiftRight := true, autopull := false, pullThresh := 0 }
        pins := { outBase := BitVec.ofNat 5 uartTxPin, outCount := 1
                  sidesetBase := BitVec.ofNat 5 uartTxPin, sidesetCount := 1
                  setBase := BitVec.ofNat 5 uartTxPin, setCount := 1 } }
    init := [ .set .pins 1, .set .pindirs 1 ]
    pins := [("tx", uartTxPin)] }

/-! ## The receiver

`in` and `jmp pin` both read the RX pin. If a stop bit is low, something is wrong with the frame:
the program drops the byte and raises interrupt flag 4 plus its machine's number. -/

/-- RXD, GPIO 2. -/
def uartRxPin : Nat := 2
/-- The machine that the receiver runs on in the scenarios and proofs. -/
def uartRxSm : Nat := 1

/-- Waits for a falling edge, then looks at the line in the middle of each of the eight bits, and
checks the stop bit. -/
def uartRxProgram : Program :=
  { name := "uart_rx"
    lines :=
      [ { label := some "start", stmt := .wait false .pin 0 }
      , { stmt := .set .x 7, delay := 10 }
      , { label := some "bitloop", stmt := .in_ .pins 1 }
      , { stmt := .jmp .decX "bitloop", delay := 6 }
      , { stmt := .jmp .pin "good_stop" }
      , { stmt := .irq false false 4 true }
      , { stmt := .wait true .pin 0 }
      , { stmt := .jmp .always "start" }
      , { label := some "good_stop", stmt := .push false true } ] }

/-- The receiver at `8 * div` clocks per bit. -/
def uartRx (div : Nat) : Firmware :=
  { program := uartRxProgram
    config := withWrap uartRxProgram
      { clkdiv := BitVec.ofNat 16 div
        exec := { jmpPin := BitVec.ofNat 5 uartRxPin }
        shift := { inShiftRight := true, autopush := false, pushThresh := 0 }
        pins := { inBase := BitVec.ofNat 5 uartRxPin
                  setBase := BitVec.ofNat 5 uartRxPin, setCount := 1 } }
    init := [ .set .pindirs 0 ]
    pins := [("rx", uartRxPin)] }

/-- The transmitter assembles, so `Firmware.words` isn't empty for it. -/
theorem uartTx_assembles : (uartTx 1).assembles = true := by decide
/-- The receiver assembles. -/
theorem uartRx_assembles : (uartRx 1).assembles = true := by decide

/-- The UART firmware that `corollary emit` writes. -/
def uartAll : List (String × Firmware) := [("uart_tx", uartTx 1), ("uart_rx", uartRx 1)]

end Corollary.Programs
