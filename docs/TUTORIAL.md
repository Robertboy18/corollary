# Tutorial: a protocol Corollary wasn't designed for

Say you’ve got a device that speaks a protocol this chip has never seen. Can you get it working without changing the hardware? Let’s write a program, simulate it, prove a property in Lean and check it on the Verilog. You can follow along without knowing Lean.

Pick whichever starting point you have.

1. **A new idea.** Write the program in Lean. You’ll get firmware, a clock-by-clock comparison with Verilog and a theorem.
2. **An existing Raspberry Pi Pico program.** Convert the `.pio` file to firmware with `tools/pio2corollary.py`.
3. **A timing diagram.** [Draw the waveform](DRAWINGS.md) and let the tool search for a program.

I’ll use `edges`, the edge timer, for the first route. The complete program and simulation scenario are below, followed by the definitions and theorem statement. To check the tutorial, we removed `edges` from a copy of the repo and added it back using these snippets and registration lines. `lake exe corollary emit` reproduced `firmware/edges.*` and `scenarios/edges_uart.*` byte for byte. The source comments differ.

You need [elan](https://github.com/leanprover/elan) for Lean, and Icarus Verilog 13 and
`pip install -r test/requirements.txt` for the run on the Verilog.

## Part 1: a program written in Lean

### The problem

There's a signal on a pin that isn't ours, and we don't know its timing: the bit time of a serial link, the pulses of an
infrared code, the duty cycle of a PWM output. We want the chip to report every change of level and how long each level
lasted, so that the host can rebuild the waveform. No instruction does that. The instruction set has what it takes: a
conditional jump on a pin, a counter with a decrementing jump, and a FIFO, a small queue of words between the machine
and the host.

### The program

A machine executes one instruction per execution cycle, and an execution cycle is `divider` clocks of the chip. The plan
is one loop per level. While the pin is high, `jmp pin` and `jmp x--` take turns: two execution cycles per pass, and X,
which starts at all ones, goes down by one per pass. When the pin falls, the number of passes is the complement of X;
push it, reset X, and do the same in a second loop that waits for the pin to rise. A low phase is pushed as the
complement of its count, so bit 31 of a word says which level it describes.

```
00 0042  count_high: jmp x-- test_high
01 a02b  high:       mov x, !null        ; X := all ones
02 00c0  test_high:  jmp pin count_high  ; still high: count
03 a0c9              mov isr, !x         ; fell: ISR := number of passes
04 8000              push noblock
05 a02b              mov x, !null
06 00c8  test_low:   jmp pin rose
07 0046              jmp x-- test_low    ; still low: count
08 a0c1  rose:       mov isr, x          ; rose: ISR := complement of the number of passes
09 8000  wrap_end:   push noblock        ; wraps to `high`
```

From the sample that sees an edge to the first sample of the next loop there are four execution cycles (`mov isr`,
`push`, `mov x`, the next `jmp pin`). So a word with count `k` stands for `2k + 4` execution cycles, and the run lengths
add up with no drift. `push noblock` drops the word when the RX FIFO is full and sets the RX stall flag, so a host that
falls behind loses words, but the program never stops timing.

In Lean a program is a list of lines, each a statement with an optional label, side-set value and delay, in the syntax
of `lean/Corollary/Asm.lean`. A `Firmware` adds what a machine needs to run it: the configuration registers, the
instructions the host executes before the start, pin inversions and names for the pins. This one needs only the jump pin
and the wrap bounds, which `withWrap` takes from the labels. It sets `setCount := 0` and has no OUT or side-set pins, so
the machine can't drive anything. The host side decoder sits next to the program so that the theorem and the
documentation use the same definition.

`lean/Corollary/Programs/Edges.lean`:

```lean
import Corollary.Programs

/-! Edge timer: one RX word per level change of one pin, saying which level ended and how long
it lasted.  A count of `k` stands for `2k + 4` execution cycles; a low phase is pushed as the
complement of its count. -/

namespace Corollary.Programs

open Corollary.Asm

/-- The default pin, GPIO 19 (`ui_in[7]`), which is input only. -/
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

/-- The edge timer on `pin`, the jump pin, which it samples every `2 * div` clocks. -/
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
```

`edges_assembles` is checked by Lean's kernel, the part of Lean that checks proofs, when the file is built: a label that
doesn't exist, an operand out of range or a program longer than 32 words fails there.

### Register it and emit the image

`lean/Corollary/Programs/Emitted.lean` has the list of firmware that `corollary emit` writes. Add the module to its
imports, and `edgesAll` to `allFirmware`:

```lean
def allFirmware : List (String × Firmware) :=
  uartAll ++ spiAll ++ i2cAll ++ ps2All ++ jtagAll ++ ws2812All ++ canAll ++ swdAll ++ usbAll ++ crcAll ++
    edgesAll ++ i2cSniffAll ++ necAll
```

A theorem in `lean/RtlPins.lean`, `emitted_names`, has the names of all images, so a new name goes into its list too.

`lean/Corollary/Axioms.lean` must import every module under `lean/Corollary/`, so that the axiom check walks its
theorems. Add one line per new file to its import block:

```lean
import Corollary.Programs.Edges
import Corollary.Proofs.Edges
import Corollary.Scenarios.Edges
```

If a line is missing, a clean build stops and names it:

```
error: Corollary/Axioms.lean: axiom check: these modules are not imported by Axioms.lean, so their theorems would not be checked; add an import for each:
  import Corollary.Programs.Edges
  import Corollary.Proofs.Edges
  import Corollary.Scenarios.Edges
```

Then build and emit:

```
cd lean
lake build
lake exe corollary emit ..
```

From clean, `lake build` and the proofs about the Verilog (`lake build Rtl RtlPins`) take 196 minutes of processor time
together, most of it for the protocol proofs. `lake build corollary` builds the model and the executable alone, which
takes a minute or two. After that only the files that changed and what imports them are rebuilt.

`firmware/edges.json` now holds the words, the five configuration registers, the entry address, `"origin": 0` and
`"relocatable": true` (computed from the words: no `out pc`, no `mov pc`), `firmware/edges.lst` the listing shown above
and `firmware/edges.hex` the memory image. The JSON is what `host/corollary_host.py` loads.

### A lockstep scenario

A scenario is a list of host operations with their clocks, and an environment that drives the pads.
`lake exe corollary emit` runs it on the model and writes the scenario and its golden trace, the levels that every pin
should have. The test harness, written with cocotb (a Python library for testing Verilog), replays both on the Verilog
and compares the pads on every clock and every host read.

This scenario gives the timer a real signal: the UART transmitter on machine 0 at divider 3, and the timer on machine 2,
loaded above it in program memory (`Firmware.at`) and watching the transmitter's pin. `loadFirmware` produces the
register writes that load an image, `schedule` lays out writes, reads and pauses with the spacing the SPI port needs.

`lean/Corollary/Scenarios/Edges.lean`:

```lean
import Corollary.Scenario
import Corollary.Programs.Edges
import Corollary.Programs.Uart

/-! The UART transmitter on machine 0 at divider 3 and the edge timer on machine 2 at divider 1,
loaded above it and watching the transmitter's pin.  The host sends 0xF0 and pops two words,
then 0x0F and pops four. -/

namespace Corollary

open Programs

/-- The edge timer measures a UART. -/
def scEdgesUart : Scenario :=
  let tx := uartTx 3
  let (ops0, t0) := loadFirmware uartTxSm tx none 400 writeGap
  let (ops1, t1) := loadFirmware edgesSm ((edges 1 uartTxPin).at tx.words.length) none t0 writeGap
  let timed (n : Nat) : List HostAct := List.replicate n (.r (Reg.rxf edgesSm))
  -- a frame is ten bits of 24 clocks
  let acts : List HostAct :=
    [ .w Reg.ctrl (BitVec.ofNat 32 ((1 <<< uartTxSm) ||| (1 <<< edgesSm))),
      .w (Reg.txf uartTxSm) 0xF0, .pause 300 ] ++ timed 2 ++
    [ .w (Reg.txf uartTxSm) 0x0F, .pause 300 ] ++ timed 4 ++
    [ .r Reg.fstat, .r Reg.fdebug ]
  let (ops2, t) := schedule t1 acts
  { name := "edges_uart", cycles := t + hostGap, host := ops0 ++ ops1 ++ ops2,
    env := .stimulus [(0, BitVec.allOnes 20)] }

/-- The scenarios of this file, for `corollary emit`. -/
def edgesScenarios : List Scenario := [scEdgesUart]

end Corollary
```

In `lean/Main.lean` add `import Corollary.Scenarios.Edges` and append `edgesScenarios` to `allScenarios`. Build, emit,
and look at what the model says:

```
$ lake build && lake exe corollary emit ..
$ lake exe corollary run edges_uart
edges_uart: 16620 cycles
  cycle 10220 read 0x16 = 0xb8
  cycle 10860 read 0x16 = 0xffffffc5
  cycle 12140 read 0x16 = 0x382
  cycle 12780 read 0x16 = 0xfffffff5
  cycle 13420 read 0x16 = 0x2e
  cycle 14060 read 0x16 = 0xffffffd1
  cycle 14700 read 0x1 = 0xf000f00
  cycle 15340 read 0x2 = 0x1000000
  ...
```

Register 0x16 is the RX FIFO of machine 2. Decoded with `edgeWord`:

| word | level | execution cycles | what it is |
|---|---|---|---|
| 0x000000B8 | high | 2 x 184 + 4 = 372 | idle since the timer started |
| 0xFFFFFFC5 | low | 2 x 58 + 4 = 120 | the start bit and the four zero bits of 0xF0 |
| 0x00000382 | high | 2 x 898 + 4 = 1,800 | its four one bits, the stop bit and the idle time |
| 0xFFFFFFF5 | low | 2 x 10 + 4 = 24 | the start bit of 0x0F |
| 0x0000002E | high | 2 x 46 + 4 = 96 | its four one bits |
| 0xFFFFFFD1 | low | 2 x 46 + 4 = 96 | its four zero bits |

24, 96 and 120 are one, four and five bit times: the bit time is 24 clocks, read off without knowing the transmitter's
divider. The golden trace is `scenarios/edges_uart.trace.json`, one row per clock: the clock, `uio_out`, `uio_oe`,
`uo_out[7:1]`, pads. To see a frame as text, here 0xA3 from the `uart_tx` scenario, one character per six clocks of
`uio[1]`:

```
$ python3 -c '
import json
rows = json.load(open("scenarios/uart_tx.trace.json"))["rows"]
print("".join("-" if rows[c][1] >> 1 & 1 else "_" for c in range(8723, 8999, 6)))'
----____--------____________----____----------
```

That is idle, the start bit, then 1 1 0 0 0 1 0 1, least significant bit first, and the stop bit.

### A theorem

A scenario is one run. A theorem can say more: here, that for a whole family of waveforms every edge is reported, with
its level, at the right time. The proof harness (`lean/Corollary/Proofs/Harness.lean`) builds a chip state with a
firmware loaded exactly as the host would load it (`loaded`), enables it and runs it against an environment
(`runCollect`). `pinRuns` describes a waveform on one pin as runs of a level.

The statement, from `lean/Corollary/Proofs/Edges.lean`:

```lean
/-- Cycle of the first falling edge. -/
def edgesT0 : Nat := 10

/-- The levels that the timer reports for the waveform low `a`, high `b`, low 20, and how many
clocks after each true edge the reported lengths put it. -/
def edgesView (a b : Nat) : List Bool × List Nat :=
  let st := enable (loaded edgesSm (edges 1)) (1 <<< edgesSm)
  let env : Env :=
    .stimulus ((0, BitVec.allOnes 20) :: pinRuns edgesPin edgesT0 [(false, a), (true, b), (false, 20)])
  let words := ((runCollect st env (edgesT0 + a + b + 32)).2.1.sm edgesSm).rx.data.map edgeWord
  let reported := (words.foldl (fun (ts, t) w => (ts ++ [t + w.2], t + w.2)) ([], 0)).1
  let actual := [edgesT0, edgesT0 + a, edgesT0 + a + b, edgesT0 + a + b + 20]
  (words.map (·.1), List.zipWith (· - ·) reported actual)

/-- Every edge is reported, with its level, 5 or 6 clocks after it happened. -/
theorem edges_reports :
    ∀ a b : BitVec 6,
      (edgesView (4 + a.toNat) (4 + b.toNat)).1 = [true, false, true, false] ∧
      ∀ lag ∈ (edgesView (4 + a.toNat) (4 + b.toNat)).2, lag = 5 ∨ lag = 6
```

What does it say? A fixed latency of five clocks (the two flip-flops of the input synchronizer and the first loop pass)
plus at most one clock, half the sample period, and no accumulated error, for 4,096 waveforms. And what doesn't it say?
Anything about other dividers, phases shorter than four clocks, a full FIFO, or waveforms outside the family. The
comment at the top of the module states that scope, and so should every new theorem.

To find out whether such a statement is true, prove it `by native_decide`: Lean compiles the model and runs it, within
seconds for most theorems. That proof trusts Lean's compiler and leaves an axiom (something that is assumed and not
proved), so the axiom check fails the build with

```
Corollary.Proofs.edges_reports depends on the axiom Corollary.Proofs.edges_reports._native.native_decide.ax_1_1
```

and the theorem needs a proof that the kernel can check alone. The kernel is too slow for 4,096 runs one after the
other, so `lean/Corollary/Lanes` runs many of them at once, each in its own lane of large natural numbers
([`docs/VERIFICATION.md`](VERIFICATION.md#how-the-kernel-runs-the-chip), "How the kernel runs the chip"). The shortest
example is in `lean/Corollary/Proofs/Ps2.lean`, one run per byte. The file has it in two steps, and in one piece it is:

```lean
/-- Every byte is received, with the right parity bit and stop bit, at divider 2. -/
theorem ps2_rx_frame : ∀ b : BitVec 8, ps2Result 2 b = [ps2Expected b] := fun b => by
  obtain ⟨_, -, h⟩ := Lanes.collect_all (w := 8) (N := fun _ => 4 + 24 * ps2Half) (F := ps2Start 2) (ws := []) (p := .stim)
    (sched := fun b => ps2Frame 4 ps2Half b)
    (segs := Lanes.segments (2 ^ 8) (fun _ => 4 + 24 * ps2Half) fun a => ps2Frame 4 ps2Half (BitVec.ofNat 8 a))
    (P := fun b _ st _ => (st.sm ps2Sm).rx.data == [ps2Expected b]) (st := fun _ => ps2Start 2)
    (env := fun b => .stimulus (ps2Frame 4 ps2Half b))
    (by decide +kernel) (by decide +kernel) (fun _ => List.foldl_nil) (fun b => by simp [Lanes.Peer.at]) b
  exact eq_of_beq h
```

`w` is the number of bits that pick a lane, `N` the number of clocks, `F` the chip at the start, `ws` the words pushed
into its FIFOs first, `sched` the stimulus of a lane and `P` the condition at the end, on the trace, the chip and the
environment. The second `decide +kernel` is the evaluation. `lean/Corollary/Proofs/Edges.lean` has the kernel proof of
`edges_reports`, where the runs have different lengths and the stimulus itself is computed packed.

A few habits keep the kernel fast enough. Keep the file's `irreducible` attributes, so that only the kernel evaluates a
run. Watch the memory: an evaluation keeps what it computed until it is done, about 50 MB for each second. So split the
domain into several evaluations before one needs more than a few GB, and set `Elab.async` to false so that they run one
after the other. A statement that doesn't run the chip needs none of this: `decide +kernel` or a structural proof does
it, as for `edges_assembles` and the theorems of `lean/Corollary/Proofs/Relocate.lean` and
`lean/Corollary/Proofs/Pioasm.lean`.

### On the Verilog

The harness finds scenarios by listing `scenarios/`, so nothing in `test/` changes:

```
cd test
make COCOTB_TEST_FILTER=test_scenario_edges_uart
python -m cocotb_tools.check_results results.xml
```

The test replays the 37 host operations through the SPI port at the clocks that the model assumed, and compares 16,620
clocks of pads and the eight reads. If the Verilog and the model disagreed about any instruction that the program uses,
about the FIFO or about the clock in which a host pop takes effect, the words or the pads would differ and the test
would fail with the first differing clocks. `make` runs it with all the others, and `make GATES=yes` does the same on a
routed netlist, the gates of a finished layout.

### On the board

The image loads like any other. We haven't run this on a board yet:

```python
corollary.load(2, Corollary.firmware("firmware/edges.json"))
corollary.enable(1 << 2)
w = corollary.get(2)                              # one word per level change
low = w >> 31
cycles = 2 * ((~w & 0xFFFFFFFF) if low else w) + 4
```

`Corollary.retarget(fw, jmp=15)` moves it to another input, and `corollary.set_clkdiv(2, d)` sets the sample period to
`2 d` clocks.

### Checklist

| step | file |
|---|---|
| program, firmware, host side codec, `_assembles` | `lean/Corollary/Programs/<Name>.lean` |
| scenario | `lean/Corollary/Scenarios/<Name>.lean` |
| theorem, with its scope in the docstring | `lean/Corollary/Proofs/<Name>.lean` |
| lists and imports | `lean/Corollary/Programs/Emitted.lean`: `allFirmware`. `lean/Main.lean`: `allScenarios`. `lean/RtlPins.lean`: `emitted_names` |
| imports for the axiom check | `lean/Corollary/Axioms.lean` |
| generated, committed | `firmware/<name>.{json,lst,hex}`, `scenarios/<name>.json`, `scenarios/<name>.trace.json` |

A new peer (a model of the device that the program talks to) needs the same state machine twice, in
`lean/Corollary/Scenario.lean` and in `test/test.py`. The stimulus, loopback, I2C target, CAN node and SWD target
environments cover many protocols without that.

## Part 2: importing a .pio program

Corollary keeps the instruction encoding of the RP2040 PIO, so a program written for `pioasm`, the assembler of the
Raspberry Pi pico-sdk, runs from the same instruction words. `tools/pio2corollary.py` turns a `.pio` file into the
firmware JSON that `host/corollary_host.py` loads.

1. Get pioasm, once: `tools/build_pioasm.sh` needs git, cmake and a C++ compiler, and a few seconds. Any pioasm of
   pico-sdk 2.3.0 or later works: put it on `PATH` or name it in `$PIOASM`.

2. Ask whether Corollary has everything the program uses:

   ```
   $ tools/pio2corollary.py --check tools/pio/pico-examples/manchester_encoding.pio
   manchester_tx (6 words): ok
   manchester_rx (6 words): ok
   ```

3. Convert. A `.pio` file holds the instructions. Which pins they use, the shift directions and what runs before the
   start are set up by the C function in its `% c-sdk` block. Restate that function as options:

   | pico-sdk call | option |
   |---|---|
   | `sm_config_set_out_pins(&c, base, n)` | `--out-pins BASE N` |
   | `sm_config_set_set_pins(&c, base, n)` | `--set-pins BASE N` (as on a Pico, `set pins` writes no pin without it) |
   | `sm_config_set_sideset_pins(&c, base)` | `--sideset-pins BASE` |
   | `sm_config_set_in_pins(&c, base)` | `--in-pins BASE` |
   | `sm_config_set_jmp_pin(&c, pin)` | `--jmp-pin PIN` |
   | `sm_config_set_out_shift(&c, right, autopull, n)` | `--out-shift left\|right auto\|manual N` |
   | `sm_config_set_in_shift(&c, right, autopush, n)` | `--in-shift left\|right auto\|manual N` |
   | `sm_config_set_clkdiv(&c, div)` | `--clkdiv N`, an integer (`Corollary.set_clkdiv` changes it later) |
   | `sm_config_set_mov_status(&c, type, n)` | `--mov-status tx\|rx N` |
   | `pio_sm_init(pio, sm, offset + label, &c)` | `--entry LABEL` (default: the first instruction) |
   | `pio_sm_set_pins...`, `pio_sm_set_consecutive_pindirs`, `pio_sm_exec` | `--init "set pins, 0"`, one per instruction, in order; `--init-set-pins BASE N` if those pins aren't the program's SET pins |
   | `gpio_set_oeover`, `gpio_set_outover`, `gpio_set_inover` with `GPIO_OVERRIDE_INVERT` | `--oe-inv PINS`, `--out-inv PINS`, `--in-inv PINS` |
   | `sm_config_set_fifo_join` | none: the FIFOs hold four words each way |
   | `pio_gpio_init`, pull-ups | none: the pins are wired; pull-ups are on the board |

   `.side_set`, `.wrap`, `.in`, `.out`, `.set`, `.mov_status` and `.clock_div` in the source are read from pioasm and
   need no option. Pins are Corollary GPIO numbers: 0..7 are `uio[0..7]` (both directions), 8..14 are `uo_out[1..7]`
   (outputs), 15..19 are `ui_in[3..7]` (inputs). `--pin NAME=GPIO` names a pin for use in the other options. The clock
   is the chip's 25 MHz divided by an integer: a program that takes `c` execution cycles per bit runs at
   `25 MHz / (c * clkdiv)`.

   Worked example, the Manchester transmitter and receiver of pico-examples (Corollary doesn't ship them):

   ```
   $ tools/pio2corollary.py tools/pio/pico-examples/manchester_encoding.pio -p manchester_tx \
       --pin tx=0 --sideset-pins tx --set-pins tx 1 --out-shift right auto 32 \
       --init "set pins, 0" --init "set pindirs, 1" --entry start -o manchester_tx.json
   $ tools/pio2corollary.py tools/pio/pico-examples/manchester_encoding.pio -p manchester_rx \
       --pin rx=1 --in-pins rx --jmp-pin rx --set-pins rx 1 --in-shift right auto 32 \
       --init "set pindirs, 0" --init "set x, 1" --init "set y, 0" --init "wait 1 pin 0" \
       -o manchester_rx.json
   ```

   These are the two commands of `tools/examples/manchester.sh`, and the JSON files they write are in `tools/examples/`.
   Each holds the words, the five configuration registers, the init instructions, the entry address and a listing:

   ```
   00 b542  do_1:       nop side 0 [5]
   01 1b04              jmp start side 1 [3]
   02 bd42  do_0:       nop side 1 [5]
   03 b342              nop side 0 [3]
   04 6021  start:      out x, 1
   05 0022              jmp !x do_0
   ```

4. Load and run, on the demo board or in simulation, with `host/corollary_host.py`. With a wire from `uio[0]` to
   `uio[1]`:

   ```python
   tx = Corollary.firmware("manchester_tx.json")
   rx = Corollary.firmware("manchester_rx.json")
   corollary.load(0, tx)            # machine 0, program memory 0..5
   corollary.load(1, rx, origin=6)  # machine 1, program memory 6..11
   for word in (0, 0x0FF0A55A, 0x12345678):
       corollary.put(0, word)
   corollary.enable(0b11)
   print([hex(corollary.get(1)) for _ in range(3)])  # ['0x0', '0xff0a55a', '0x12345678']
   ```

   `tools/examples/test_manchester.py` does exactly this with the Verilog, through the SPI port:

   ```
   cd test && PYTHONPATH=../tools/examples make COCOTB_TEST_MODULES=test_manchester
   ```

   The three words come back, one bit per 12 clocks at divider 1 (2.08 Mbit/s at 25 MHz). Neither program was changed.

### Limits of the import

`pio2corollary.py` refuses a program, and says why, when it uses something the chip doesn't have:

* RP2350 (PIO version 1) instructions and modes: `mov pindirs`, `wait jmppin`, `irq prev` and `irq next`,
  `mov rxfifo[]`, `mov osr, rxfifo[]`, `wait gpio` above 31, `.fifo txput`, `txget`, `putget`, `.mov_status irq`, an
  `.in` pin count below 32;
* encodings the RP2040 reserves, among them `in status`, which pioasm accepts;
* a fractional clock divider, a status level above 7, a nonzero `.origin`.

It converts with a note `.fifo tx` and `.fifo rx` (no FIFO joining), and a pin group, jump pin or `wait` that reaches
GPIO 20..31 (these don't exist here: they read zero and ignore writes).

All 44 programs from pico-examples and Pico-PIO-USB pass `--check`. That tells you the encodings and directives work. We actually ran the eleven shipped ports and the two Manchester programs.

Before you port something, check [the PIO differences](ISA.md#compatibility-with-the-rp2040-pio). Corollary has an integer divider, 20 pins, four-word FIFOs and 32 instruction words shared by three machines. Autopull and autopush differ in some cases. Also, if your program needs a CPU response within a few bit times, the SPI round trip can be too slow.

Corollary's CRC unit isn't part of the PIO. Its configuration can be added to any program (`--crc-poly`, `--crc-in`,
`--crc-out`, `--crc-right`), but the two instructions that read and write the CRC register have no pioasm mnemonic and
can only be written as `.word`. Programs that need them, or a theorem, are better written in Lean as in Part 1.
