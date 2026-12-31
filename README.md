# Corollary — A programmable I/O chip verified in Lean

I’m a lot more comfortable writing proofs in Lean than designing chips. So when I saw Jane Street’s protocol emulator ASIC challenge, I figured I’d give it a shot and see how far I could get :)

Corollary is my entry. You load a short program onto the chip to tell it how to talk to another device. The same hardware can send a byte over UART, read a PS/2 keyboard or set the color of an LED.

What got me interested was the timing diagram. You can draw exactly what you want a pin to do, clock by clock. I wanted to know how much of the work I could get Lean to check, starting with that drawing and going all the way down to the Verilog.

You can [try it in simulation](#try-it-yourself). The layout passes Tiny Tapeout’s precheck, but there’s no silicon yet.

## What does sending a byte actually look like?

Here’s what happens when you ask Corollary to send `0xA3` over UART, a way of sending bits one at a time over a wire.

![Simulation showing 13 SPI register writes followed by the UART frame for 0xA3](docs/figures/uart_pins.svg)

Most of that picture is setup. The host makes 13 writes over SPI to load the program, configure it and queue the byte. Zoom in on the transmit pin at the end.

Here’s the [actual statement in Lean](docs/RTL_PROOF.md#one-example).

```lean
theorem pins_uart_tx (b : BitVec 8) :
    (onPins (uartTxW 1 b) 120 UartTx.idleEnv).1.map (pinDrive uartTxPin) =
    List.replicate 3258 none ++ List.replicate 977 (some true) ++ (uartTxExpected 1 b 34).map some
```

`none` means the chip leaves the pin alone for 3,258 clocks. Then it drives the pin high for 977 clocks. `uartTxExpected` starts with another nine idle clocks before the start bit. The picture is for `0xA3`, but `(b : BitVec 8)` means the proof covers all 256 bytes with the setup and idle inputs above.

Each of the [20 programs](docs/PROTOCOLS.md) that ship with Corollary has at least one proof about what happens at the pins.

## Can I just draw what I want?

If I already have a timing diagram, why am I writing the program by hand?

Here’s a header for LIN, a protocol used in cars.

```text
cell 8
out 1 lin --_____________-_-_-_-_-_-_abcdefgh----
```

Read the second line as a picture of pin 1 over time. A dash is high, an underscore is low, and `abcdefgh` are eight bits you get to choose. Each character lasts eight clock cycles, except the first, which lasts nine here.

![From a LIN drawing to a program and a Lean theorem, with three example bytes read by a second chip](docs/figures/film.svg)

`lake exe draw prove` searches for a program and generates a theorem connecting it to the drawing. Lean checks that the program produces the requested signal for every choice of those eight bits, with the other inputs held high.

My favorite detail here is that **nine runs cover all 256 bytes**. Try zero, then turn on each bit individually. The checker proves that the payload doesn’t change the path through the program and that the relevant operations preserve XOR up to a constant. So those nine runs tell you how to [reconstruct all 256](docs/DRAWINGS.md#how-can-nine-runs-cover-256-bytes).

Sometimes the same drawing is enough to generate both the sender and the receiver. That worked for [15 of the 22 drawings tried](tools/draw/LINK.md). This one comes from a Jane Street test.

![One waveform from a Jane Street test used to generate programs for two chips](docs/figures/two_chips.svg)

For this example, the proof even allows the two chips’ clocks to differ by up to 5%, subject to [when each chip starts](tools/draw/LINK.md#with-a-clock-for-each-chip).

You can also [play a waveform of any length](docs/DRAWINGS.md#and-a-waveform-of-any-length) on one pin in 440 ns steps with just six instructions, provided the host computes the levels and keeps up.

## What’s on the chip?

![SPI port, shared program memory, three state machines and their connections to the pins](docs/figures/chip.svg)

If you’ve used the Raspberry Pi Pico, you might recognize the idea from the RP2040’s programmable I/O (PIO). Corollary has three little processors called state machines. They share 32 words of program memory. Each has its own queues for sending and receiving data and [hardware to compute checksums](docs/DESIGN.md#what-corollary-does-differently-from-the-pio-and-why) as bits come in.

The programs cover UART, SPI, I²C, CAN, SWD, JTAG, PS/2, WS2812 LEDs, infrared and low-speed USB. [Coverage varies](docs/PROTOCOLS.md). CAN can only transmit, PS/2 and infrared can only receive, and USB signaling alone takes all 32 words. You’d still need more to build a USB device.

One thing I wouldn’t have guessed going in was that the cells could take up just 42% of the 8 × 4 Tiny Tapeout tiles and a [fourth state machine still wouldn’t fit](docs/DESIGN.md#how-many-machines). The problem was finding room for the wires. The three-machine layout passes precheck and meets the 25 MHz timing target at the slow, typical and fast corners.

## How much of this is verified?

I started with a model of the chip in Lean. If I made a mistake translating it into Verilog, the proofs about my model could all pass and the chip could still send the wrong byte.

![How the Lean model connects to the Verilog through Yosys, with the assumptions at each step](docs/figures/proof_chain.svg)

For the [proof connecting it to the hardware design](docs/RTL_PROOF.md), Yosys translates the SystemVerilog into a circuit representation that Lean can work with. Once you prove that the circuit agrees with the model, the result about the pins follows as a corollary. Hence the name :)

- **The circuit and the model** agree on 23 of 24 output signals at every clock from reset, for every input sequence, given the register accesses decoded by the circuit’s SPI port.
- **The SPI port and the remaining signal** have separate proofs for one SPI timing pattern. The proof for MISO, the wire the host reads from, excludes sessions that read `GPIO_IN`.
- **Most program proofs** cover one transaction at one clock divider. The [trusted tools](docs/RTL_PROOF.md#what-it-trusts) include Yosys, Z3 and a compiled SAT certificate checker.
- **The physical layout** is outside the Lean proof. Yosys and ABC separately compare the gates against the Verilog. All [7,894 comparisons](tools/netlist/README.md) passed. I haven’t tested a fabricated chip.

How much would the tests catch on their own? We tried [deliberately introducing faults](tools/netlist/README.md#how-good-is-the-evidence). Of 4,744 random changes that affect circuit behavior in at least one state, the 32 test scenarios caught 62%. Even after adding randomized tests, 28 slipped through.

## How well does it work on other people’s examples?

| What I tried | What worked |
| --- | --- |
| [Protocols understood by sigrok](tools/draw/SIGROK.md), an open source logic analyzer toolkit | 44 of 61 have a drawing with a proof. The decoders read 41 of those 44. |
| [350 waveform diagrams from Jane Street’s public repos](tools/draw/hardcaml/README.md#all-their-public-pictures) | In simulation, Corollary reproduced the single-bit signals in 255 diagrams, excluding clocks. |
| [1,480 distinct PIO programs from GitHub](docs/PIO_PROGRAMS.md#next-to-the-datasheet) | The converter accepted 1,415 with unchanged instruction words. For 1,396 there’s also a proof of agreement with a model of the RP2040 datasheet under the conditions below. |

![PIO program counts for conversion, simulation against an emulator and proofs against the datasheet model](docs/figures/pio_corpus.svg)

Accepting a program says very little about whether it’ll do what its author intended. For example, the converter drops a FIFO configuration directive in eight cases and warns about unavailable pins in 81.

The PIO proofs use state machine 0, with automatic pulls and pushes off and up to four words preloaded. After that the host can use only the queues and interrupt flags, with no forced instructions. Reads from an empty receive queue are unspecified. For 867 programs, the comparison also assumes both designs see the same pin level whenever the program samples it.

## Try it yourself

With Python 3 and Icarus Verilog installed, run this from the repo root.

```bash
python3 tools/draw/replay/replay.py play tools/draw/replay/can_frame.vcd --out /tmp/pins.vcd
```

This replays a recorded CAN frame in simulation, compares the output pin against the recording every clock cycle and saves the waveform to `/tmp/pins.vcd`.

If you work on chip design or hardware verification, I’d genuinely love to know what I’m missing here, especially what you’d want to check before sending this off to be fabricated. Feel free to open an issue or a PR!

## Docs

- [Build and run the proofs](docs/BUILDING.md) · [Draw a waveform](docs/DRAWINGS.md) · [Add a protocol](docs/TUTORIAL.md)
- [Chip design](docs/DESIGN.md) · [Instruction set](docs/ISA.md) · [Protocol rates and limits](docs/PROTOCOLS.md)
- [Verification](docs/VERIFICATION.md) · [Results](docs/RESULTS.md) · [Checking the proofs in AnTT](docs/ANTT.md)
- [Repo overview and glossary](docs/OVERVIEW.md) · [Related work](docs/RELATED.md) · [All docs](docs/README.md)

## How I used AI

I spent a lot of time watching YouTube videos and asking my EE friends for help along the way. I made the design decisions and directed the work. Claude Code wrote the original code, proofs, tests and docs and ran the layout tools. I used Codex for reviews, fixes and editing. I wrote more about [how I used both](docs/AI.md) and [what the reviews caught](docs/ISSUES.md).

## Credits and license

Corollary is open source under the Apache License 2.0. It uses the [Tiny Tapeout template](docs/README.md#credits-and-licenses). Eleven programs are ports from pico-examples and Pico-PIO-USB, and `i2c_fast` builds on one of those ports. See [third-party notices](THIRD_PARTY_NOTICES.md) for the original licenses and credits, including the Jane Street drawings.
