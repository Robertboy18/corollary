import Corollary.Programs

/-!
# Serial Wire Debug programs

SWD is how you program and debug an ARM microcontroller with two wires, a clock (SWCLK) and one data
line that both sides take turns on (SWDIO). This is the debugger's side of it (ARM Debug Interface
v5), as one program on one state machine. SWCLK is its side-set pin, and SWDIO is the pin of `out`,
`in` and `set`. One transfer looks like this:

```
host:    start APnDP RnW A[2] A[3] parity stop park | Trn |
target:                                                    ACK[0..2]
write:                                                              | Trn | WDATA[0..31] parity
read:                                                               RDATA[0..31] parity | Trn
```

Each field goes lowest bit first. The host drives while SWCLK is low and the target samples at the
rising edge; the target drives from the rising edge on, and the host samples just before the next
one. `Trn` (turnaround) is one clock with both drivers off and the pull-up holding the line high.

The host packs the words, and the machine does the timing, the turnarounds and the sampling:

* TX word 1 is the request. Bits 7:0 are the request byte, with the start bit at bit 0, and bit 8
  repeats RnW, so that the program can branch on it (`swdRequest`).
* TX words 2 and 3, only for a write: the 32 bits of data, then the parity in bit 0 (`swdWrite`).
* RX word 1 has the three ACK bits, right justified (`swdAckOk` is 1).
* RX words 2 and 3, only for a read: the 32 bits of data, then the parity in bit 0.

After the parity bit the machine drives SWDIO low for eight more clocks, which a target needs to
finish a write, and then stops with SWCLK low until the next request. It always goes through the
data phase, whatever the ACK was. That is what the protocol asks for when overrun detection is on in
the target (CTRL/STAT.ORUNDETECT). The host is supposed to look at the ACK and try again on WAIT. A
line reset (fifty clocks with SWDIO high) is no transfer, so the host makes one by hand, with single
instructions through SMn_INSTR while the machine is off.

SWCLK has four execution cycles, so it runs at the core clock over `4 d`. With divider 2 at 25 MHz,
as in the scenario, that is 3.125 MHz.

The end of the file has a model of a target, for the scenarios and the theorems.
-/

namespace Corollary.Programs

open Corollary.Asm

/-- SWCLK, `uo_out[5]`. -/
def swdClk : Nat := 12
/-- SWDIO, `uio[3]`. -/
def swdIo : Nat := 3
/-- The machine that the program runs on in the scenarios and proofs. -/
def swdSm : Nat := 0

/-- The program. It fills 31 of the 32 words of the memory. -/
def swdProgram : Program :=
  { name := "swd", sidesetCount := 1, wrapTarget := some "entry"
    lines :=
      -- request: eight bits from the host, stalls here between transactions
      [ { label := some "entry", stmt := .set .x 7, side := some 0 }
      , { label := some "req_loop", stmt := .out .pins 1, side := some 0, delay := 1 }
      , { stmt := .jmp .decX "req_loop", side := some 1, delay := 1 }
      -- turnaround: release SWDIO (the RnW flag follows the request byte in the word)
      , { stmt := .set .pindirs 0, side := some 0, delay := 1 }
      , { stmt := .out .y 1, side := some 1, delay := 1 }
      -- three ACK bits, sampled at the rising edge, pushed right justified
      , { stmt := .set .x 2, side := some 0, delay := 1 }
      , { label := some "ack_loop", stmt := .in_ .pins 1, side := some 1, delay := 1 }
      , { stmt := .jmp .decX "ack_loop", side := some 0, delay := 1 }
      , { stmt := .in_ .null 29, side := some 0 }
      , { stmt := .out .null 23, side := some 0 }
      , { stmt := .jmp .notY "do_write", side := some 0 }
      -- read: 32 data bits and the parity from the target, then a turnaround
      , { stmt := .set .x 31, side := some 0 }
      , { label := some "rd_loop", stmt := .in_ .pins 1, side := some 1, delay := 1 }
      , { stmt := .jmp .decX "rd_loop", side := some 0, delay := 1 }
      , { stmt := .in_ .pins 1, side := some 1, delay := 1 }
      , { stmt := .in_ .null 31, side := some 0, delay := 1 }
      , { stmt := .nop, side := some 1, delay := 1 }
      , { stmt := .jmp .always "tail", side := some 0 }
      -- write: a turnaround, then 32 data bits and the parity from the host
      , { label := some "do_write", stmt := .nop, side := some 1, delay := 1 }
      , { stmt := .set .pindirs 1, side := some 0 }
      , { stmt := .set .x 31, side := some 0 }
      , { label := some "wr_loop", stmt := .out .pins 1, side := some 0, delay := 1 }
      , { stmt := .jmp .decX "wr_loop", side := some 1, delay := 1 }
      , { stmt := .out .pins 1, side := some 0, delay := 1 }
      , { stmt := .nop, side := some 1, delay := 1 }
      , { stmt := .out .null 31, side := some 0 }
      -- idle: SWDIO low and driven, eight clocks
      , { label := some "tail", stmt := .set .pins 0, side := some 0 }
      , { stmt := .set .pindirs 1, side := some 0 }
      , { stmt := .set .x 7, side := some 0 }
      , { label := some "idle_loop", stmt := .nop, side := some 0, delay := 1 }
      , { stmt := .jmp .decX "idle_loop", side := some 1, delay := 1 } ] }

/-- The machine's settings: both shift registers go right (lowest bit first), with autopull and
autopush at 32 bits. -/
def swdConfig (div : Nat) : SMConfig :=
  let (bottom, top) := wrapBounds swdProgram
  { clkdiv := BitVec.ofNat 16 div
    exec := { wrapBottom := BitVec.ofNat 5 bottom, wrapTop := BitVec.ofNat 5 top }
    shift := { outShiftRight := true, inShiftRight := true, autopull := true, autopush := true
               pullThresh := 0, pushThresh := 0 }
    pins := { outBase := BitVec.ofNat 5 swdIo, outCount := 1
              inBase := BitVec.ofNat 5 swdIo
              setBase := BitVec.ofNat 5 swdIo, setCount := 1
              sidesetBase := BitVec.ofNat 5 swdClk, sidesetCount := 1 } }

/-- SWDIO is driven low. SWCLK is low from reset, and every instruction of the program sets it. -/
def swdInit : List Op := [ .set .pins 0, .set .pindirs 1 ]

/-- The names of the pins. -/
def swdPins : List (String × Nat) := [("swclk", swdClk), ("swdio", swdIo)]

/-- The program assembles. -/
theorem swdProgram_assembles : (assemble swdProgram).toBool = true := by decide

/-! ## The host's words -/

/-- Is the number of ones among the low `n` bits of `v` odd? -/
def oddOnes (v n : Nat) : Bool := (List.range n).foldl (fun c i => c + v / 2 ^ i % 2) 0 % 2 = 1

/-- The parity of a data word, the bit that follows it on the wire. -/
def swdParity (w : Word) : Bool := oddOnes w.toNat 32

/-- The request byte, bit 0 first: start (1), APnDP, RnW, A[2], A[3], the parity of those four, stop
(0) and park (1). `a` is bits 3:2 of the address of the register. -/
def swdRequestByte (apndp rnw : Bool) (a : BitVec 2) : BitVec 8 :=
  let a2 := a.getLsbD 0
  let a3 := a.getLsbD 1
  let parity := (apndp ^^ rnw) ^^ (a2 ^^ a3)
  BitVec.ofNat 8 (129 + (if apndp then 2 else 0) + (if rnw then 4 else 0) + (if a2 then 8 else 0) +
    (if a3 then 16 else 0) + (if parity then 32 else 0))

/-- The FIFO word of a request: the request byte in bits 7:0, and RnW once more in bit 8. -/
def swdRequest (apndp rnw : Bool) (a : BitVec 2) : Word :=
  (swdRequestByte apndp rnw a).setWidth 32 ||| (if rnw then 256 else 0)

/-- The three FIFO words of a write: request, data, parity. -/
def swdWrite (apndp : Bool) (a : BitVec 2) (data : Word) : List Word :=
  [swdRequest apndp false a, data, if swdParity data then 1 else 0]

/-- The one FIFO word of a read. The machine answers with three: ACK, data, parity. -/
def swdRead (apndp : Bool) (a : BitVec 2) : List Word := [swdRequest apndp true a]

/-- The word in the RX FIFO if the target says OK. For WAIT it is 2, and for FAULT it is 4. -/
def swdAckOk : Word := 1

/-- The SWD host, with SWCLK at the core clock over `4 * div`. -/
def swd (div : Nat) : Firmware :=
  { program := swdProgram, config := swdConfig div, init := swdInit, pins := swdPins }

/-- The SWD firmware that `corollary emit` writes. -/
def swdAll : List (String × Firmware) := [("swd", swd 1)]

end Corollary.Programs

namespace Corollary

/-! ## A target to talk to

It answers every request with OK, writes down each request and each word that it is given, with
whether their parity was right, and answers reads with the words of `readData`, one after the other
and then zeros. Everything happens at the rising edge of SWCLK: it samples SWDIO and then decides
what to drive until the next edge. So the host sees each bit one edge later. `SwdTarget` in
`test/test.py` is the same. -/

/-- An SWD target, with everything that it remembers between two clocks. -/
structure SwdTarget where
  /-- The pin that is SWCLK. -/
  swclk : Nat
  /-- The pin that is SWDIO. -/
  swdio : Nat
  /-- The words that it answers reads with. -/
  readData : List Word
  /-- SWCLK one clock ago, to see its rising edges. -/
  clkPrev : Bool := false
  /-- Where in a transfer we are: 0 request, 1 turnaround, 2 ACK, 3 read data, 4 turnaround before a
  write, 5 write data, 6 turnaround after a read. -/
  phase : Nat := 0
  /-- Bits of the current phase so far. -/
  bitCnt : Nat := 0
  /-- The bits that it has collected in this phase. -/
  shift : Nat := 0
  /-- The request was a read. -/
  rnw : Bool := false
  /-- Which word of `readData` is next. -/
  readIdx : Nat := 0
  /-- The target drives SWDIO in this clock, at `level`. -/
  drive : Bool := false
  /-- The level that it drives. -/
  level : Bool := false
  /-- The request bytes that it has got, the oldest first, each with whether its form and parity
  were right. Nothing depends on this. It's for the theorems to look at. -/
  requests : List (Nat × Bool) := []
  /-- The words that it was given, the oldest first, each with whether its parity was right. Also
  only for looking at. -/
  written : List (Nat × Bool) := []
  deriving Repr

namespace SwdTarget

/-- The word that it answers the next read with. -/
def readWord (m : SwdTarget) : Word := m.readData.getD m.readIdx 0

/-- Is this request byte well formed? Start 1, stop 0, park 1, and an even number of ones among
APnDP, RnW, A[2], A[3] and the parity bit. -/
def requestOk (r : Nat) : Bool :=
  r % 2 = 1 ∧ r / 64 % 2 = 0 ∧ r / 128 % 2 = 1 ∧ !Programs.oddOnes (r / 2) 5

/-- One clock of the target, from the levels of SWCLK and SWDIO in this clock. -/
def step (m : SwdTarget) (clk swdio : Bool) : SwdTarget :=
  let m' :=
    if ¬(clk ∧ ¬m.clkPrev) then m
    else match m.phase with
    | 0 =>
        -- request bits, LSB first (a low line before the start bit is an idle cycle)
        if m.bitCnt = 0 ∧ ¬swdio then m
        else
          let shift := m.shift + (if swdio then 2 ^ m.bitCnt else 0)
          if m.bitCnt = 7 then
            { m with phase := 1, bitCnt := 0, shift := 0, rnw := shift / 4 % 2 = 1,
                     requests := m.requests ++ [(shift, requestOk shift)] }
          else { m with shift := shift, bitCnt := m.bitCnt + 1 }
    | 1 =>
        -- turnaround, then drive the first ACK bit (OK is 1, 0, 0)
        { m with phase := 2, bitCnt := 0, drive := true, level := true }
    | 2 =>
        -- the host has just sampled ACK bit `bitCnt`
        if m.bitCnt < 2 then { m with bitCnt := m.bitCnt + 1, level := false }
        else if m.rnw then { m with phase := 3, bitCnt := 0, level := m.readWord.getLsbD 0 }
        else { m with phase := 4, drive := false }
    | 3 =>
        -- the host has just sampled read bit `bitCnt`, where 32 is the parity bit
        if m.bitCnt < 31 then
          { m with bitCnt := m.bitCnt + 1, level := m.readWord.getLsbD (m.bitCnt + 1) }
        else if m.bitCnt = 31 then
          { m with bitCnt := 32, level := Programs.oddOnes m.readWord.toNat 32 }
        else { m with phase := 6, drive := false, readIdx := m.readIdx + 1 }
    | 4 =>
        -- turnaround before the host's data
        { m with phase := 5, bitCnt := 0, shift := 0 }
    | 5 =>
        -- write data bits, LSB first, then the parity bit
        if m.bitCnt < 32 then
          { m with shift := m.shift + (if swdio then 2 ^ m.bitCnt else 0), bitCnt := m.bitCnt + 1 }
        else
          { m with phase := 0, bitCnt := 0, shift := 0,
                   written := m.written ++ [(m.shift, Programs.oddOnes m.shift 32 == swdio)] }
    | _ =>
        -- turnaround after the read data, and the host takes the line back
        { m with phase := 0, bitCnt := 0, shift := 0 }
  { m' with clkPrev := clk }

end SwdTarget

end Corollary
