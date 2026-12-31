# Results

All 45 tests passed on both the Verilog and the layout’s gate netlist. Lean accepted the proofs. At 25 MHz, the worst timing corner had 14.32 ns to spare in a 40 ns cycle. Tiny Tapeout precheck passed 10/10. These are pre-fabrication results.

The *RTL* is the Verilog in `src/`. Yosys turns it into a *netlist* of gates and wires. OpenROAD places the cells and routes the wires. Magic, KLayout and Netgen check the result. Running this *flow* is called *hardening*. Each timing *corner* combines process, voltage and temperature. We checked slow, typical and fast corners.

## Where the numbers come from

All figures for the tapeout build come from the Tiny Tapeout flow for SG13CMOS5L that `tt-gds-action@ttihp27a` runs, the
one the Tiny Tapeout template uses on its main branch since 2026-10-27, run locally. The four SystemVerilog files that
it read are the ones in the repository, and so is `info.yaml`, but for the words of its description. `src/config.json`
differs in two places: the tapeout build c2 was run with 16 OpenROAD threads, where the file has 4, and before the
comment on `GRT_ADJUSTMENT` had its present wording. The tag of that action moved in December. The December runs, and
with them c2, have tt-support-tools `main` at 18d83711, LibreLane 3.1.0 (the `ghcr.io/librelane/librelane:3.1.0` image)
and IHP-Open-PDK at e73adb40. The November runs have tt-support-tools `main` (9d13ff3e), LibreLane 3.1.0.dev4 (the
`ghcr.io/librelane/librelane:3.1.0.dev4` image), OpenROAD, Magic, Netgen and KLayout, and IHP-Open-PDK at 89d42ee6,
installed through ciel as the actions do. The September and October runs further down used the earlier flow:
tt-support-tools on its `ihp-sg13cmos5l` branch, LibreLane 3.1.0.dev3 and IHP-Open-PDK at 2bbec755.

## Verification

Unless a row says otherwise, these were measured with at most eight processor cores, on the repository as it was on
2026-11-11. That's after the fixes that followed the two reviews of that month, with the Verilog of build n2, four new
programs and the new checks. The gate level and precheck rows are those of build n2 below, except the two that name a
run of the `gds` workflow and the two that name build c2.

Some rows were measured in December 2026: those on the Lean build, the axiom check, the proof about the Verilog and the
PIO programs from GitHub, and those on the comparison of the netlist, the delays, the planted faults, sigrok's decoders
and Jane Street's test.

After the project was renamed, we ran these again on a fresh clone with every name changed, with the same results:

* the Lean build with its axiom check, `emit`, the netlists of `lean/Rtl` and the bytes played into the SystemVerilog,
* the cocotb suite, 24 of the wide seeds, the 100,000 one-clock vectors and the seeded bugs,
* the Manchester programs and the PIO comparison,
* the unit tests and MicroPython.

### The proofs

An axiom is a statement that Lean takes without a proof. Three belong to its logic, and every other one would be a gap,
so the build lists them.

| check | result |
|---|---|
| Lean build (`lake build`, Lean 4.35.0): model, assembler, bijection and layout proofs, protocol and CRC theorems, the UART stream theorem, relocation, the pioasm comparison, the axiom check | passes; 196 minutes of processor time, 38 min of wall time with seven files at a time and 6.2 GB for the largest process, as one clean build with `KernelProofs`, `Rtl` and `RtlPins` |
| axiom check, printed by the build (`lean/Corollary/Axioms.lean`) | 619 theorems about the model in 77 modules, none depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound` |
| `uart_tx_frame_div1` and `_div3` restated (`lake build KernelProofs`) | passes, seconds after the default build |
| the Verilog does what the model does (23 of its 24 outputs, with the register accesses that its SPI port decodes), and every shipped program from the SPI pins (`lake build Rtl RtlPins`, [`docs/RTL_PROOF.md`](RTL_PROOF.md)) | passes; 681 theorems in 92 modules, none depends on an axiom other than those three and the 258 that `bv_decide` adds for the certificates of a SAT solver that it had compiled code check |
| the netlists of `lean/Rtl` made again from `src/` with Yosys 0.55 and compared with Yosys's own export for solvers (SMT) in Z3 (`tools/rtl/regen.sh`) | no difference from the committed files; every next value, output and reset value equal; five texts with a planted error refused |
| one byte of every theorem from the SPI pins, played into the SystemVerilog with Icarus Verilog (`tools/rtl/sim/run.sh`) | 37 of 37 runs: all 23 output signals as the theorem says in every clock, and, in the 17 runs in which the host reads, MISO at each rising edge of SCK in a read |

### The Verilog in simulation

The same chip in a simulator, next to the model. cocotb is a library for tests of Verilog in Python, and a scenario is a
run that the model has computed before, with every pin in every clock.

| check | result |
|---|---|
| `lake exe corollary emit ..` | 20 firmware images and 32 scenarios, identical to the committed files, 6 s |
| Verilator 5.036 `--lint-only -Wall` of `src/` | three UNOPTFLAT warnings, on the arrays of the machine chain (`ch_out`, `ch_dir`, `ch_irq`), each of which Verilator treats as one signal; element `g + 1` is computed from element `g`, so there is no combinational loop. No other warning. An earlier row of this table said "no warnings", measured with a Verilator version that wasn't recorded |
| harness and driver unit tests (`python -m unittest test_unit`) | 26 of 26 pass |
| converter and pioasm table tests (`python -m unittest test_pio2corollary`) | 31 of 31 pass with pioasm built; without it 26 pass and 5 are skipped |
| cocotb suite on the Verilog: 4 port tests, 32 scenarios, 4 driver tests through an SPI adapter, 5 with the bit-banged driver | 45 of 45 pass (`test_spi_overlong_transaction` as an expected failure, [`docs/ISSUES.md`](ISSUES.md) R1), 642,943 compared clocks in the scenarios, 4 min 29 s |
| wide random scenarios on the Verilog (`corollary fuzz`, seeds 1 to 320, not committed) | 320 of 320 pass, 14,351,820 compared clocks, 41,920 host operations; 8.5 minutes in 8 processes |
| one clock of `corollary_sm` from random states, Verilog against model (`corollary tick`, `test/tick`) | 2,000,000 vectors (random states and inputs), none mismatching (seeds 1001 to 1008, measured while the simulation checks were written; `corollary_sm.sv`, `corollary_fifo.sv` and the vector generator are unchanged since, but for the project's name); 100,000 vectors of seed 1 on this tree, none mismatching, 98.5 s of simulation |
| bugs that we planted in copies of `corollary_sm.sv` (`test/tick/mutants.sh`, 20,000 vectors of seed 2) | 12 of 12 found, 5 min; the committed scenarios find 8 of the 12 and with 40 wide seeds 10 (measured while the simulation checks were written, table in [`docs/VERIFICATION.md`](VERIFICATION.md)) |
| coverage of `src/` under the scenarios and the I2C driver tests (`test/coverage`, Verilator 5.036) | 39 of 39 tests pass on the Verilator model, 8 min 9 s; statements 120 of 120, branches 105 of 106, condition terms 170 of 177, signal bits toggled 80.2 %. With wide seeds 1 to 40 added: branches 106 of 106, condition terms 172 of 177 (the five left are the reads of the fourth slot), toggled 94.4 %. Again in December, on the sources as they are and with scenario `slot3`: 40 of 40 tests pass; statements 120 of 120, branches 103 of 104, condition terms 167 of 170, toggled 78.2 %; with wide seeds 1 to 40 branches 104 of 104, condition terms 169 of 170, toggled 91.9 % |
| host driver and examples under MicroPython (Python for microcontrollers, here its Unix port v1.29.0) (`host/smoke.py`) | passes |

### Other people's PIO programs

PIO is the programmable I/O of the RP2040, the chip on a Raspberry Pi Pico, and pioasm its assembler.

| check | result |
|---|---|
| the Manchester programs of pico-examples, converted by `tools/pio2corollary.py`, on the Verilog (`tools/examples/test_manchester.py`) | 1 of 1 passes |
| 1,480 PIO programs from GitHub, drawn at random (`tools/pio_random/compare.py`) | they are the distinct programs in 1,500 files, without 37 that are copies of official examples. 1,041 of the files have a row in the table, 92 are assembler refusals (pioasm itself doesn't accept them), and the other 367 have only copies. 1,415 accepted by `tools/pio2corollary.py` with their instruction words unchanged, 89 of them with a note on something that the chip doesn't have (joined FIFOs for 8, whose directive is dropped, and for 81 a GPIO from 20 to 31 in the configuration of the conversion); the 688 that an RP2040 emulator can judge ran on the Verilog, once each: seven output pins, the registers X, Y, ISR and OSR and the level of the RX FIFO are as in the emulator in each of 960 clocks, and so are the received words (for 674 with the emulator as published, for all 688 with two errors in it corrected) |
| a theorem for each of these programs (`tools/pio_random/theorems.py`) | 1,396 of the 1,415 that are accepted have one that Lean's kernel has checked: on its pins the Verilog does what the RP2040's datasheet says, without the automatic FIFO transfers (autopull and autopush), for 529 with no condition on the run and for 867 as long as the run is steady ([`docs/PIO_PROGRAMS.md`](PIO_PROGRAMS.md) says what that means); the other 19 run data as an instruction. It is about machine 0 with any configuration that the chip has (so without joined FIFOs, and with GPIO 20 to 31 low), at most four words in the FIFO when it is switched on, and a host that from then on uses the FIFOs and the IRQ flags and forces no instruction (what it reads from an empty RX FIFO is left open). A run of its own, not part of CI (what GitHub runs on every push); it compares the hash of each file, needs all 1,500 of them and exactly 92 assembler refusals, and checks the axioms of every theorem. No real RP2040 was compared |

### Drawings and recordings

The tool `draw` turns the drawing of a waveform into a program and a theorem about it.

| check | result |
|---|---|
| 13 drawings from the waveforms in a test of Jane Street's UART (`tools/draw/judge.py tools/draw/hardcaml`) | 13 of 13 with a program and a theorem from reset, 12 of them also for any number of frames (11 whose frames the host starts, and one that waits for its wire; `tx_two_6n1_letters` has only the first theorem) |
| the 350 waveforms printed in the 28 public repositories of Jane Street's with Hardcaml in their name: 14 of these have some, in 91 files, documentation included (`tools/draw/hardcaml/expect.py public`, Icarus Verilog 13) | 255 can be played: they have one to eight signals of one bit besides their clocks, each 0 or 1 all the time and printed large enough. The program of `Player.every_waveform_eight` plays them on the Verilog, 3,078 steps: no difference in any of 270,864 clocks, and the pins, printed as Hardcaml prints them, are the text in the file for all 750 signals. Clocks and buses aren't played and not compared. Of the other 95 pictures 44 have no signal of one bit besides their clocks, 18 are printed too small, 17 have more than eight such signals and 16 have an X or a Z in one |
| recordings played by the program of `Player.every_waveform`, on the Verilog in Icarus Verilog 13 (`tools/draw/replay/replay.py`) | 1,000 random words on one pin and 1,000 on eight, each from a host that sends one every 352 clocks and from one with a random rhythm: as in the theorems in each of 4 x 352,000 clocks; a file of 100 random CAN frames at 125 kbit/s with 534 stuffed bits: sigrok's decoder reads identifier, data and CRC of all 100 from the pins |
| 60 diagrams in WaveDrom, a text format for timing diagrams, from 60 GitHub repositories, picked at random (`tools/draw/wavedrom/wavedrom.py sample`) | 12 are too big for the tool: 7 have more than 32 bits and 5 more than 15 lines. Of the other 48, 24 have a program and a theorem from reset, 18 of them with the lines as they come in the diagram, which was the rule before the first run, and 6 with the lines in another order or with constant levels from the host, two rules that were added later. For the other 24 the tool found no program, for one of these because there was no answer in 900 seconds. To get the 60, 319 files were looked at, and all of them are in `sample.tsv` |
| two chips on the wires of one drawing (`tools/draw/judge.py --link`) | 15 of 22 drawings with two programs and a theorem that every bit arrives: the 5 from Jane Street's test and 10 of the 17 examples (in 3 of these a line that the drawing leaves open at first is low). For 11 of the 15 there is a second theorem for two chips with a clock of their own, if these differ by no more than 0.5 to 5.8 %, depending on the drawing (4 to 5.8 % for the 5 from Jane Street's test), the listener is switched on at least one of its clocks before the sender, and the sender before its first edge. In Icarus, with two clocks, random words and random phases, no word is wrong in 660 rounds in these ranges. The first wrong one comes 0.1 to 1.4 percentage points outside of them on the nearer side and 0.1 to 4.5 on the other one (`tools/draw/links_simulated.tsv`) |
| the decoders of sigrok, free software for logic analyzers, on the drawings of its own list (`tools/draw/decode/decode.py`, libsigrokdecode at 71f4514) | 41 of 44 are read, for each of 100 random values: the decoder prints what `tools/draw/decode/cases.py` expects, each kind of message in the right order, and none of the warnings that are ruled out there. 29 were played as drawn, 6 with something around them or more than once, and 6 without some of their values; with one corrected drawing it is 42; one wrong letter is noticed in 1,010 of 1,025 cases (`--flip --values 25`); the recorded pins of 13 of 13 scenarios are read |

### The gates of the layout

Tests on the *gate level* run the netlist of the layout instead of the Verilog. The precheck is the set of checks that
every design has to pass before Tiny Tapeout takes it.

| check | result |
|---|---|
| the netlist that GitHub's `gds` workflow routed (run 52039677341, the same file as that of build c2) against `src/`, for all states (`tools/netlist/equal.py`, Yosys 0.55 and ABC) | 7,894 of 7,894 comparisons equal: 2,584 registers and 24 outputs, and 118 registers that never change; 39 of 40 netlists with one planted change refused, and the change in the other one makes no difference |
| the 32 scenarios on that netlist with the delays of the layout (`tools/netlist/delays.py`, Icarus Verilog 13, a clock of 40 ns) | 32 of 32 as in the model at the slow corner (1.08 V, 125 °C) and at the fast one (1.32 V, -40 °C): no output differs in any of 642,943 clocks, and all 6,976 bits that the host reads are right. The last change of an output comes 4.6 ns after the clock edge at the slow corner and 2.0 ns at the fast one. 103 minutes of processor time for each corner |
| random faults planted in the circuit of `src/` (`tools/netlist/faults.py`, seed 1) | 5,110 faults, one at a time. 4,744 change a reset value, a next value or an output: the 32 scenarios find 2,964 (62.48 %), 87 more are changed reset values, one clock from random states finds 1,665, and for the 394 that are left the circuits are compared for all states: ABC shows that 366 change nothing, and for each of the other 28 the SAT solver in Yosys finds a state in which it changes a next value or an output. None is left open. Some of the states can't come up in a run from reset |
| the suite as it was before those fixes (2 port tests, 27 scenarios, 3 driver tests) on the routed gate level netlist of build n2 (Icarus Verilog 13, as in the Tiny Tapeout action) | 32 of 32 pass |
| the whole suite on the netlist that GitHub's `gds` workflow routed from the same Verilog (run 42978408727, 2026-11-11, job `gl_test`) | 45 of 45 pass (`test_spi_overlong_transaction` as an expected failure) |
| wide random scenarios, seeds 1 to 40, on the routed netlist of a local layout of the same Verilog as n2 (measured while the simulation checks were written) | 40 of 40 pass, 1,784,601 compared clocks |
| the whole suite on the routed netlist of build c2, December's layout (Icarus Verilog 13) | 45 of 45 pass (`test_spi_overlong_transaction` as an expected failure) |
| Tiny Tapeout precheck on the layout of build c2 | 10 of 10 pass, the full KLayout DRC (design rule check) included |
| Tiny Tapeout precheck on the layout of build n2, 8x4 template | 10 of 10 pass, including the full KLayout SG13CMOS5L DRC (about two hours, single threaded) and the Verilog syntax check new on tt-support-tools `main` |
| Tiny Tapeout precheck in the same run of the `gds` workflow | 10 of 10 pass, 59 min 24 s |

## The tapeout build: three machines at 8x4 tiles

This is the layout that we submit. DRC checks the geometry against the rules of the factory, and LVS (layout versus
schematic) checks that the wires and transistors in the layout are the circuit that was asked for. An antenna violation
is a wire that is so long that it could collect enough charge during production to damage a gate. Slack is the time to
spare: at a positive setup slack a signal arrives before the clock edge that needs it, and at a positive hold slack it
stays long enough after it. Slew, capacitance and fanout are explained under "Electrical checks".

| metric | c2, December, the tapeout build | n2, November |
|---|---|---|
| die | 1724.16 x 710.64 µm (1,225,260 µm²), 8x4 tiles | 1724.16 x 710.64 µm (1,225,260 µm²), 8x4 tiles |
| clock | 25 MHz (40 ns period) | 25 MHz (40 ns period) |
| standard cells | 37,151, of them 2,584 flip-flops | 36,137, of them 2,584 flip-flops |
| buffers added by repair | 13,052 | 13,135 |
| clock tree buffers | 455 | 552 |
| standard cell area | 512,866 µm² | 517,240 µm² |
| utilization | 42.4 % | 42.8 % |
| routed wire length | 2,701,166 µm | 2,627,692 µm |
| detailed routing violations | 0 | 0 |
| Magic DRC errors | 0 | 0 |
| LVS errors | 0 | 0 |
| antenna violations | 0 | 0 |
| maximum slew, capacitance and fanout violations | 0 in every corner | 0 in every corner |
| worst slew at the slow corner, limit 2.51 ns | 1.69 ns | 2.19 ns |
| worst setup slack | slow 14.32 ns, typical 23.82 ns, fast 29.41 ns | slow 13.64 ns, typical 23.42 ns, fast 29.11 ns |
| worst hold slack | slow 0.66 ns, typical 0.32 ns, fast 0.13 ns | slow 0.57 ns, typical 0.24 ns, fast 0.06 ns |
| power estimate of the flow, typical corner | 5.6 mW | 5.9 mW |

The worst path runs from a program counter through the program memory read, the decode and the execute logic of a
machine, in c2 to the register of the pin values. Its slack doesn't say how fast the design can go. The resizer, the
step that makes gates stronger and adds buffers, stops once the 40 ns constraint is met. So the slack left over changes
from run to run, with placement and with how many buffers the electrical repair inserts (below).

OpenROAD runs with four threads (`OPENROAD_THREADS`), as on GitHub's runners. The thread count doesn't change the
layout: the same configuration run with 4 and with 32 threads gave byte identical routed netlists and DEF files. The
figures above come from local runs, n2 with 8 threads and c2 with 16.

Moving to the `ttihp27a` flow changed one default that matters. LibreLane, the program that runs the flow, maps logic in
version 3.1.0.dev4 with ABC's `DELAY 4` script unless told otherwise, where 3.1.0.dev3 used `AREA 0`. On Corollary that
script upsizes and buffers at synthesis: 37,124 cells, 11,271 of them buffers, against 22,279 with `AREA 0`. Global
routing, which plans the way of each wire, then ends with 35,992 overflowing routing cells (squares with more wires than
tracks) against 23. `src/config.json` sets `SYNTH_STRATEGY` to `AREA 0`. The newer Yosys also removes the 118 flip-flops
of the fourth configuration slot, which can only hold their reset values, since three machines are built. A read of that
slot returns the same constants, as the model specifies.

## Electrical checks

Static timing analysis adds up the delays of gates and wires without a simulation. Besides setup and hold it checks
three electrical limits on every net:

* the slew at each pin, the time that a signal takes to change its level: 2.51 ns at the slow corner, from the standard
  cell tables;
* the capacitance that an output drives: 0.3 pF;
* its fanout, the number of inputs that it drives: 8.

The last two are the defaults of the library. The first layout with three machines met timing but broke all three at the
slow corner: 339 slew, 42 capacitance and 246 fanout violations, the worst a 6.6 ns slew.

Two things caused them. The resizer, which buffers a gate that drives too much, estimates wire load from the capacitance
per µm in the technology LEF (the file that describes the metal layers), about 0.092 fF/µm on Metal2 to Metal4. The
extracted layout has 0.173, 0.205 and 0.130 fF/µm on those layers (a least squares fit over its 30,218 routed signal
nets, R² 0.993). So every estimate was about half the real load, and the repair pass after global routing, which reads
per layer values, had none at all. And Metal3, the only horizontal routing layer, is 82 % full, so detailed routing
takes some nets around it at two to four times their span. The worst were gates of the smallest size driving 1 to 3 mm
of wire. 191 of the fanout violations were clock tree leaf buffers with up to 18 flip-flops each.

This is what `src/config.json` does about it now:

* The flow gets the fitted capacitances (`LAYERS_RC`).
* It repairs again on the global routes (`RUN_POST_GRT_DESIGN_REPAIR`), with wider margins.
* It buffers every net longer than 250 µm before routing can detour it (`DESIGN_REPAIR_MAX_WIRE_LENGTH`).
* Fanout is limited to 8 (`MAX_FANOUT_CONSTRAINT`).
* At most 8 flip-flops hang on a clock leaf buffer (`CTS_SINK_CLUSTERING_SIZE`).

The extra buffers then left two paths 14 ps short of hold at the fast corner, so the hold margin is 0.2 ns and timing is
repaired again on the global routes (`RUN_POST_GRT_RESIZER_TIMING`). The repair has a price: 9,512 more cells than the
first layout, nearly all buffers, 32 % more cell area (578,527 against 438,497 µm²) and a power estimate of 6.2 mW
instead of 5.3.

That build, f2 below, took longer than the six hours that a GitHub action may run, and the Tiny Tapeout action stopped
it in Magic DRC. Global routing never clears the overflow of this layout. Each time it gave up, it removed the double
spacing rule of one clock net and started its 50 overflow iterations again. That made seven rounds per pass, half an
hour per pass on GitHub's runner, and there are five passes. With no spacing rule on the clock nets (`CTS_APPLY_NDR`)
and 20 iterations (`GRT_OVERFLOW_ITERS`) a pass takes two minutes here, and the layout is as clean. The table below has
the runs that led there.

LibreLane 3.1.0 routes the design differently from 3.1.0.dev4, and with November's settings one net broke the slew limit
at the slow corner, with 2.89 ns at two pins (run h1 below). Its pins are 207 µm apart and its route was 1,249 µm long.
The flow repairs slew once on the global routes and timing after that, and the timing repair ends with a new global
routing. While that routing can't clear its overflow, its rip-up sends some nets around the full Metal3 layer, and no
slew repair follows. `GRT_ADJUSTMENT` is the share of the tracks that global routing leaves free, 0.3 unless told
otherwise. With 0.25 the overflow cleared and the slew limit held (v1).

The project was then renamed, and with it the four letters in the chip's ID register. That constant changes what
synthesis makes of the logic: 23,600 cells instead of 22,931, on 1 % less area. The names change nothing. With the old
number in the register the synthesized netlist is the old one, line for line, but for the name of the top module. With
the new netlist, 0.25 left one overflowing routing cell after 20 iterations, and one net was on its way to 3.90 ns (c1).
`src/config.json` now has 0.18, the value that the router's own warning suggests. The overflow clears in every pass,
global routing takes half the time, and the slew limit holds (c2).

The flow only warns when a slew or capacitance limit is broken, so a green run doesn't show it. The numbers to read are
the `design__max_slew_violation__count` rows in `stats/metrics.csv` of the submission.

## Synthesis (Yosys and ABC, SG13CMOS5L typical library, flattened)

How much area the gates need before anything is placed, for two, three and four machines. How many of them fit was
decided later, by the wires ([`docs/DESIGN.md`](DESIGN.md#how-many-machines), "How many machines").

| design | two machines | three machines | four machines |
|---|---|---|---|
| September's Verilog (no CRC unit, 32-bit pin registers) | 242,388 µm² | 337,086 µm² | 432,074 µm² |
| CRC unit and trimmed pin registers | 264,089 µm² | 360,862 µm² | 474,533 µm² |

Per machine, about 68,600 µm² of state machine and 20,300 µm² of FIFOs. With input inversion, the shift counts and the
lint cleanup the design with three machines is 362,643 µm². The fixes of the first review by a second agent (FIFO
admission, address decode, the GPIO_IN path of the output only pins, side-set priority and the rest) bring it to
366,312 µm².

## Place and route runs

Every layout that we tried, in order, because the settings only make sense with what went wrong before them.

September, two machines, 6x4 tiles (1289 x 711 µm), September's Verilog:

| variant | clock | placement | routing | slow corner setup slack |
|---|---|---|---|---|
| A (5x4 tiles) | 20 ns | density 45 | global routing congested (Metal2 63 %, Metal3 72 %), detailed routing too slow to finish | |
| B | 20 ns | density 40 | clean after 3 iterations | -12.2 ns |
| C | 20 ns | density 30 | stalled at 972 violations | |
| D | 20 ns | density 50, cell padding | clean after 2 iterations | -7.1 ns |
| F | 40 ns | density 40 | clean | +6.4 ns |
| G | 40 ns | density 40, asynchronous reset | clean | -0.06 ns |
| H | 40 ns | density 40, asynchronous reset, mux read memories | clean | +1.39 ns, the September tapeout build |

October, 40 ns clock, density 40. Slew, capacitance and fanout counts are at the slow corner.

| run | machines, tiles | Verilog and settings | outcome |
|---|---|---|---|
| v3 | three, 8x4 | September's Verilog | global routing ended with 1,987 overflowing routing cells, nearly all on Metal3; stopped early in detailed routing |
| v4 | four, 8x4 | September's Verilog | still clearing global routing overflow when stopped |
| v3c | three, 8x4 | CRC unit, trimmed pin registers | no global routing overflow, detailed routing clean, slack +9.56 ns |
| v4c | four, 8x4 | CRC unit, trimmed pin registers | 41 % utilization after placement; 45 minutes in global routing without clearing its overflow; stopped |
| v2c | two, 6x4 | CRC unit, trimmed pin registers | clean, 0 DRC, LVS and antenna errors, slack +7.98 ns, gate level suite 20 of 20 |
| v3d | three, 8x4 | as v3c, repair after global routing | as v3c, 348 slew violations instead of 353 |
| v3e | three, 8x4 | input inversion and the shift counts | clean, 0 DRC, LVS and antenna errors, slack +1.28 ns |
| v3f, v3g | three, 8x4 | as v3e, repair after global routing; density 45 | clean, slack +1.46 and +2.10 ns |
| v3h | three, 8x4 | as v3e, constrained at 34 ns | clean, worst path 36.6 ns at the slow corner |
| r2 | three, 8x4 | as v3e after the lint cleanup | clean, slack +1.28 ns; 339 slew, 42 capacitance, 246 fanout violations |
| r3a | three, 8x4 | review fixes, repair after global routing | clean, slack +2.48 ns; 709 slew, 55 capacitance, 242 fanout violations |
| r5a, r5b | three, 8x4 | review fixes, fitted wire capacitances, repair after global routing, clock leaves of 8; r5b with wider repair margins | clean, slack +7.92 and +8.85 ns; 51, 6, 39 and 45, 0, 26 violations |
| r6a, r6b, r6c | three, 8x4 | as r5b, fanout limit 8, and wires limited to 400 µm, 250 µm, or slew repaired to 1.5 ns | clean, slack +11.88, +11.03 and +10.24 ns; 5, 0, 3, then none, then 48, 0, 18 violations; all three missed hold at the fast corner, by 14, 22 and 54 ps on the worst path |
| f1 | three, 8x4 | as r6b, hold margin 0.2 ns | hold met; slack +9.25 ns; 5 slew violations on two nets, the worst 3.04 ns, one of them routed 1,193 µm for a 153 µm span |
| f2 | three, 8x4 | as f1, timing repaired again after global routing | clean, 0 DRC, LVS and antenna errors, no slew, capacitance or fanout violations, slack +9.05 ns, hold +0.10 ns at the fast corner; precheck 9 of 9 and gate level suite 32 of 32, but over the six hour limit of the GitHub action |
| g1, g2 | three, 8x4 | as f2, no spacing rule on clock nets; g2 also 20 global routing iterations | g1 one fanout violation; g2 clean, 0 DRC, LVS and antenna errors, no slew, capacitance or fanout violations, slack +10.74 ns, hold +0.06 ns at the fast corner, precheck 9 of 9, gate level suite 32 of 32; the October tapeout build |

November, the `ttihp27a` flow, same Verilog and settings as g2.

| run | machines, tiles | settings | outcome |
|---|---|---|---|
| n1 | three, 8x4 | as g2, LibreLane's new default synthesis strategy `DELAY 4` | 37,124 cells after synthesis, 11,271 of them buffers; global routing ended with 35,992 overflowing routing cells, Metal3 at 101 %; stopped |
| n2 | three, 8x4 | as n1, `SYNTH_STRATEGY` `AREA 0` | clean, 0 DRC, LVS and antenna errors, no slew, capacitance or fanout violations, slack +13.64 ns, hold +0.06 ns at the fast corner, precheck 10 of 10, gate level suite 32 of 32; the November tapeout build |

December, the `ttihp27a` flow at its new version, LibreLane 3.1.0. The Verilog is November's. From c1 on it has the new
names and the new ID register.

| run | machines, tiles | settings | outcome |
|---|---|---|---|
| h1 | three, 8x4 | as n2 | clean, 0 DRC, LVS and antenna errors, slack +12.84 ns, hold +0.11 ns at the fast corner, precheck 10 of 10, gate level suite 45 of 45, but 2 slew violations on one net, 2.89 ns |
| v1 | three, 8x4 | as h1, `GRT_ADJUSTMENT` 0.25 | clean, 0 DRC, LVS and antenna errors, no slew, capacitance or fanout violations, slack +15.46 ns, hold +0.12 ns at the fast corner, precheck 10 of 10, gate level suite 45 of 45 |
| c1 | three, 8x4 | as v1, renamed | one overflowing routing cell left by global routing, 31 nets with detours over 500 µm (3 in v1), 3.90 ns predicted for one net from the global routes; stopped in detailed routing |
| c2 | three, 8x4 | as c1, `GRT_ADJUSTMENT` 0.18 | clean, 0 DRC, LVS and antenna errors, no slew, capacitance or fanout violations, slack +14.32 ns, hold +0.13 ns at the fast corner, precheck 10 of 10, gate level suite 45 of 45; the tapeout build |

On this process signals route on Metal2 to Metal4 only and Metal3 is the single horizontal layer. That is the limit, not
cell area. The step from v3 to v3c did two things: it trimmed the pin registers (the first Verilog kept all 32 bits of
the pin value and direction registers, [`docs/DESIGN.md`](DESIGN.md)), and it added the CRC unit. v2c was the fallback
in case the 8x4 tile wasn't offered. Tiny Tapeout has since confirmed 8x4 as final for the March 2027 shuttle.

## Earlier findings

The first gate level run of the September design, with a synchronous reset, failed every scenario on a FIFO counter
stuck at an unknown value. [`docs/VERIFICATION.md`](VERIFICATION.md) has the analysis, and the switch to an asynchronous
reset that fixed it. Variant G missed the slow corner by 60 ps on the program memory read path because memories written
as flat vectors with indexed part selects synthesize to shifters. Variant H rewrote them as one register per word, read
through multiplexers.

On GitHub the viewer job of the `gds` workflow puts the layout (GDS is its file format) on a web page. It needs GitHub
Pages switched on for the repository, which a private repository has only on some plans, and the artifact `gds_render`
of the GDS job. When it fails, the GDS, precheck and gate level jobs aren't affected and their results can be read as
always. If the artifact is missing, the GDS job has to run again first.
