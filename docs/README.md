# The documentation

If you’re new to chip design like me, I’d start with [a waveform](DRAWINGS.md). You can see what the chip should do before you read any Verilog. The [overview](OVERVIEW.md) has a glossary if you get lost :)

[Try it](BUILDING.md#quick-start) · [Architecture](DESIGN.md) · [Instruction set](ISA.md) · [Protocols and
pins](PROTOCOLS.md) · [Verification](VERIFICATION.md) · [Add a protocol](TUTORIAL.md)

| page | what it has |
|---|---|
| [OVERVIEW.md](OVERVIEW.md) | everything in the repository with its counts, why each part exists, and a glossary |
| [RELATED.md](RELATED.md) | how it compares to other work: the PIO's tools, hardware proofs, equivalence checkers, Hardcaml, sigrok, AnTT |
| [DRAWINGS.md](DRAWINGS.md) | why drawings work, what they are good for and how far they go |
| [PIO_PROGRAMS.md](PIO_PROGRAMS.md) | what became of 1,480 PIO programs from GitHub |
| [FLEXIBILITY.md](FLEXIBILITY.md) | seven ways to check that the chip runs protocols that it wasn't designed for |
| [PROTOCOLS.md](PROTOCOLS.md) | the shipped programs, with their rates, limits, theorems and pins |
| [TUTORIAL.md](TUTORIAL.md) | how to write a program, prove something about it, or import a `.pio` file |
| [DESIGN.md](DESIGN.md) | the architecture, and why it is like this: why a PIO, how many machines, the CRC unit, why there's no Ethernet |
| [ISA.md](ISA.md) | the instruction set, and where it differs from the RP2040's PIO |
| [REGISTERS.md](REGISTERS.md) | the register map and the host's SPI protocol |
| [VERIFICATION.md](VERIFICATION.md) | what is proved, what is tested and what is trusted |
| [RTL_PROOF.md](RTL_PROOF.md) | the proof that the Verilog does what the model does, and what it leaves out |
| [ANTT.md](ANTT.md) | the theorems rechecked by AnTT's two kernels |
| [BUILDING.md](BUILDING.md) | quick start, the full suite, and what is in which folder |
| [RESULTS.md](RESULTS.md) | the numbers of the builds, the tests and the layout |
| [ISSUES.md](ISSUES.md) | every finding of the reviews and what was done about it |
| [info.md](info.md) | the datasheet page, with the external hardware that each protocol needs |
| [AI.md](AI.md) | which AI tools were used, and for what |
| [figures](figures/README.md) | where the numbers in the figures come from |

The tools have their own pages, listed in [tools/README.md](../tools/README.md).

## The chip

The host loads programs and data over SPI. Each machine can run one instruction per clock and has a four-word transmit queue. A built-in CRC unit keeps up with incoming bits. See [the design choices](DESIGN.md) and [PIO differences](ISA.md#compatibility-with-the-rp2040-pio).

## Protocols

Check [PROTOCOLS.md](PROTOCOLS.md) for pin assignments, rates and proofs. I’d start with UART if you just want to see a byte go out.

## Three things to know

* The [layout](RESULTS.md) meets 25 MHz at all three corners and passes precheck. So far we’ve only run simulations. No silicon, FPGA or demo board tests yet.
* Three machines share 32 instruction words. Low-speed USB signaling takes all 32. CAN only sends, and PS/2 and infrared only receive.
* The [proofs](RTL_PROOF.md#what-it-trusts) rely on Yosys, Z3 and a compiled SAT certificate checker. SPI uses eight clocks per bit, and readback excludes sessions that read `GPIO_IN`. Most program proofs cover one transaction at one divider. [Gate comparisons](../tools/netlist/README.md) run separately.

## Where things are

* [Building and testing](BUILDING.md): the full suite, random runs, the netlists made again from `src/`, the layout
* [Pins](PROTOCOLS.md#pins): which pad is which GPIO, and the default pins of the programs
* [Standard settings](PROTOCOLS.md#standard-settings): dividers, rates and bus times for UART, SPI and I2C
* [USB low speed](PROTOCOLS.md#usb-low-speed): how the three machines share the work
* [Repository layout](BUILDING.md#repository-layout): what is in which folder
* [Registers](REGISTERS.md), [results of the builds and test runs](RESULTS.md), [the review ledger](ISSUES.md), [the
  datasheet page with the external hardware](info.md)

## Credits and licenses

Corollary is released under the Apache License 2.0 (see `LICENSE`), except for the parts that come from other projects
and keep their own licenses. [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md) has all of these, with the license
texts. In short:

* **The programs.** The instruction set follows the RP2040's PIO closely, so that most existing PIO programs port line
  for line. The UART programs, the two SPI controllers, `i2c` with its table `set_scl_sda` and `ws2812` are the
  pico-examples PIO programs (BSD-3-Clause, Copyright (c) 2020 Raspberry Pi (Trading) Ltd.), and `i2c_fast` is derived
  from `i2c`. `nec_rx` is from pico-examples too, and its file there names another holder (BSD-3-Clause, Copyright (c)
  2021 mjcross). The three USB programs are Pico-PIO-USB's (MIT, Copyright (c) 2021-2024 sekigon-gonnoc). Unchanged
  copies of the sources are in `tools/pio/`. And `tools/pio_random/official.json` has the instruction words of all
  programs in the two projects, so that our sample from GitHub can leave out copies of them. The notices have the
  copyright line of each file.
* **Jane Street's waveforms.** The drawings in `tools/draw/hardcaml/`, the waveforms that [the page
  there](../tools/draw/hardcaml/README.md) and [LINK.md](../tools/draw/LINK.md) quote, and the figure
  `docs/figures/two_chips.svg` with its data come from a test in one of their repositories (MIT, Copyright (c)
  2025--2026 Jane Street Group, LLC).
* **AnTT.** `tools/antt/translator.patch` changes the translator of this proof assistant and quotes lines of it, and
  `run.sh` next to it follows the steps of theirs (Apache License 2.0).
* **Tiny Tapeout.** The project template and CI (its workflows on GitHub) are theirs (Apache License 2.0).
