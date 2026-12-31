# Building and testing

I’d start with the simulation below. It takes a few seconds. Running the proofs, tests and layout comparisons takes a few CPU hours. One gap is the I2C driver’s bus timing test, which [isn’t in the repo](ISSUES.md#bugs-and-problems-found-while-fixing).

## Quick start

Install Python 3 and Icarus Verilog, then run this from the repo root. It loads a program over SPI, replays a CAN recording in 440 ns steps and compares the output pin on every clock.

```
python3 tools/draw/replay/replay.py play tools/draw/replay/can_frame.vcd --out /tmp/pins.vcd
```

For the rest, install [elan](https://github.com/leanprover/elan) (it installs the Lean version
named in `lean/lean-toolchain`), Icarus Verilog 13 and Python 3 with `pip install -r test/requirements.txt`.

```
cd lean
lake build                        # model, assembler, proofs, axiom check
lake build Rtl RtlPins            # the RTL does what the model does, every program from its pins
                                  # both from clean: 196 processor minutes
lake exe corollary emit ..        # regenerate firmware/ and scenarios/
git -C .. status --short          # prints nothing: the committed files are what Lean emits
lake exe corollary run uart_tx    # one scenario on the model: host reads and pin transitions
lake build Wave Pio draw          # drawings of waveforms and the comparison with the RP2040, after Rtl
lake exe draw prove ../tools/draw/pictures/uart_tx.txt -o /tmp   # a program for a drawing, in a file
lake env lean /tmp/uart_tx.lean                                  # with its theorem, which Lean checks
python3 ../tools/draw/judge.py ../tools/draw/pictures/uart_tx.txt /tmp/judge
                                  # both again, and Lean checks that the theorem is about this drawing
cd ../test
python -m unittest test_unit test_pio2corollary          # driver, harness and converter checks
make COCOTB_TEST_FILTER=test_scenario_uart_tx            # the same scenario on the RTL
make                                                     # the whole suite, 45 tests
python -m cocotb_tools.check_results results.xml         # non-zero if any test failed
```

[`docs/TUTORIAL.md`](TUTORIAL.md) takes a protocol that Corollary wasn't designed for from a blank Lean file to a run on
the Verilog, and imports a `.pio` program, one written for the programmable I/O (PIO) of the RP2040, the chip on a
Raspberry Pi Pico.

For a drawing of your own, put its file in the place of `uart_tx.txt`. [DRAWINGS.md](DRAWINGS.md) explains why this
works and how far it goes, and [tools/draw](../tools/draw/README.md) how to use it.

## The full suite

```
cd lean && lake build                 # Lean model, proofs and axiom check
lake build KernelProofs               # two UART theorems restated, seconds
lake build Rtl RtlPins                # the RTL does what the model does, every program from its pins
                                      # all three from clean: 196 processor minutes
lake build Wave Pio draw              # drawings and PIO programs in general, 14 minutes more
lake exe corollary emit ..            # regenerate firmware/ and scenarios/
cd ../test
python -m unittest -v test_unit       # 26 driver and harness checks
python -m unittest -v test_pio2corollary  # 31 converter and pioasm table checks
make                                  # 45 cocotb tests on the RTL with Icarus Verilog, 4.5 minutes
python -m cocotb_tools.check_results results.xml
```

The scenarios in the repository are always the same. Random ones are generated from the model each time:

```
cd lean && lake exe corollary fuzz 1 8 /tmp/wide    # eight wide random scenarios, seeds 1 to 8
cd ../test && COROLLARY_SCENARIOS=/tmp/wide make COCOTB_TEST_MODULES=test FST=-none
cd tick && make N=100000 SEED=1                      # 100,000 one-clock vectors
```

A failing wide scenario is named `test_scenario_wide<seed>`, and `lake exe corollary fuzz <seed> 1 <dir>` writes it
again. `test/coverage` needs Verilator 5.036 or newer. `tools/build_pioasm.sh` builds pioasm for the converter;
[`docs/TUTORIAL.md`](TUTORIAL.md) has the commands. `tools/rtl/regen.sh` makes the netlists of `lean/Rtl` again from
`src/` and compares them with Yosys's own export. It needs Yosys (synthesis) and Z3 (a solver), and
[`docs/RTL_PROOF.md`](RTL_PROOF.md) has the commands. Hardening, the step from Verilog to a layout, uses the Tiny
Tapeout flow for SG13CMOS5L through LibreLane. The GitHub Actions in `.github/workflows` run it, and
[`docs/RESULTS.md`](RESULTS.md) records the local runs.

And three checks of the finished layout: its netlist (its list of gates) against the Verilog, the scenarios with the
delays of its gates and wires, and random faults planted in the circuit
([`tools/netlist/README.md`](../tools/netlist/README.md) says where the files come from):

```
tools/netlist/pdk.sh /tmp/pdk
python3 tools/netlist/equal.py <netlist.v> /tmp/pdk/sg13cmos5l_stdcell_typ_1p20V_25C.lib   # a minute and a half
python3 tools/netlist/delays.py <netlist.v> /tmp/pdk <delays.sdf> slow                     # 103 minutes of processor time
python3 tools/netlist/faults.py --jobs 4 --out faults.tsv                                  # 35 minutes of processor time
```

The drawings from Jane Street's tests, diagrams in WaveDrom, the theorems about two chips, sigrok's decoders on our
drawings and the theorems for the programs from GitHub each have their commands on their own page:
[`tools/draw/hardcaml/README.md`](../tools/draw/hardcaml/README.md),
[`tools/draw/wavedrom/README.md`](../tools/draw/wavedrom/README.md), [`tools/draw/LINK.md`](../tools/draw/LINK.md),
[`tools/draw/SIGROK.md`](../tools/draw/SIGROK.md) and [`tools/pio_random/README.md`](../tools/pio_random/README.md).

## Repository layout

| path | contents |
|---|---|
| `lean/Corollary/ISA.lean` | instruction syntax, encoder, decoder, bit list helpers |
| `lean/Corollary/Config.lean` | configuration registers, packed layouts, round trip proofs, register map |
| `lean/Corollary/SM.lean` | state machine semantics, one execution cycle as a pure function, the CRC step |
| `lean/Corollary/Chip.lean` | dividers, shared pins, synchronizers, input inversion, host register file, one clock of the chip |
| `lean/Corollary/Asm.lean` | assembler with labels, side-set and delay packing, listings |
| `lean/Corollary/Programs.lean` | the `Firmware` record: configuration, init, inversions, relocation, entry point |
| `lean/Corollary/Programs/` | one module per protocol: the program, its configuration, the host side encoder or decoder and any peer model |
| `lean/Corollary/Programs/Emitted.lean` | the list of the images that `corollary emit` writes |
| `lean/Corollary/Scenario.lean` | environments, scenario runner, host operation schedules, JSON |
| `lean/Corollary/Scenarios/` | the scenarios, runs that the model and the Verilog play in lockstep: one module per protocol, plus the register walk and the random programs |
| `lean/Corollary/Lanes/` | the packed evaluator: many copies of the chip in one natural number, proved to follow the model, so that the kernel, the part of Lean that checks proofs, can run the protocol theorems |
| `lean/Corollary/Proofs/` | the ISA bijection (each word is one instruction and the other way around), the protocol and CRC theorems, the UART stream theorem, relocation, the pioasm comparison, and the proof harness |
| `lean/Corollary/Axioms.lean`, `lean/Corollary/Axioms/Check.lean` | the axiom check that runs in every build; the check itself, which the RTL proof uses too |
| `lean/Corollary/Tick.lean` | random generators and the one-clock reference for `corollary tick` |
| `lean/KernelProofs.lean` | two UART transmitter theorems as kernel checked instances |
| `lean/Rtl/`, `lean/Rtl.lean` | the netlists of `src/` (lists of registers, operations and wires, made by Yosys) as Lean definitions, and the proof that they do what the model does |
| `lean/RtlPins.lean` | the shipped programs from the SPI pins (`lean/Rtl/Pins*.lean`), and that their images are the shipped ones |
| `lean/Main.lean` | `corollary emit`, `corollary run`, `corollary fuzz`, `corollary tick` |
| `lean/Wave/`, `lean/Wave.lean` | drawings of waveforms: the language, one evaluation for all payloads and its proof, the theorems at the pins of the netlists, two chips joined by a drawing, the search for a program, the UART as a drawing, and a device that only answers to its address |
| `lean/Draw.lean` | `draw prove`, `draw play`, `draw eye`, `draw listen`, `draw link`, `draw show`, `draw check`, `draw hear` |
| `lean/Pio/`, `lean/Pio.lean` | a PIO block of the RP2040 from its datasheet, the proof that Corollary does the same under stated conditions, and the cases in which it doesn't |
| `src/` | SystemVerilog: `tt_um_robertboy18_corollary.sv` top, `corollary_sm.sv`, `corollary_fifo.sv`, `corollary_host_spi.sv` |
| `test/` | the test harness in cocotb, a Python library for tests of Verilog: SPI host driver, environments, lockstep comparison; unit tests |
| `test/tick/`, `test/coverage/` | the one-clock differential test with its seeded bugs; coverage with Verilator |
| `firmware/` | assembled programs (`.hex`, `.json`, `.lst`) generated by Lean |
| `scenarios/` | scenario descriptions and golden traces (what every pin should do in every clock), generated by Lean |
| `host/` | MicroPython driver for the demo board, its test on the RTL and a stand-in board |
| `examples/` | MicroPython scripts for the demo board |
| `tools/` | `pio2corollary.py`, the pioasm build script, the upstream `.pio` sources and pioasm's output for them, the Manchester example |
| `tools/pio_random/` | the list of 1,500 PIO files from GitHub, their comparison on the Verilog with an RP2040 emulator, and a theorem for each of 1,396 programs in them |
| `tools/draw/` | how to use `draw`, 17 example drawings, the rehearsal with 100 protocols and the drawings of sigrok's list, with their outcomes; drawings made from Jane Street's tests (`hardcaml/`) and from diagrams in WaveDrom (`wavedrom/`), two chips on one drawing (`LINK.md`), recordings played by the chip (`replay/`), and what sigrok's decoders say about our drawings (`decode/`) |
| `tools/pio_spec/` | the comparison of `lean/Pio/Spec.lean` with an RP2040 emulator |
| `tools/netlist/` | the layout's netlist against the Verilog, the scenarios with the layout's delays, and random planted faults with the checks that find them |
| `tools/rtl/` | the translation of `src/` to Lean with its check in Z3, and a run of every theorem from the pins in Icarus Verilog |
| `docs/` | instruction set, registers, design notes, verification, the RTL proof, tutorial, issues ledger, results, datasheet page, protocols with their pins and settings, flexibility, drawings, other people's PIO programs, an overview with all counts, how it compares to other work, the use of AI tools, this page, and a list of all pages (`README.md`) |
| `docs/figures/` | the figures, the script that draws them, and the recorded runs that it reads |
