# Flexibility: what can be checked

Can the chip run a protocol I hadn’t thought of when I picked the design? Here are seven ways to check, from programs written after the hardware was fixed to proofs that cover whole families of programs.

## 1. Programs written without changing the hardware

`i2c_fast`, `edges`, `i2c_sniff` and `nec_rx` needed no change of the RTL (register transfer level), the Verilog
description of the chip in `src/`. The state machine, `src/corollary_sm.sv`, hasn't changed since October but for the
project's name in it, and the commit that added them changes nothing in `src/`. (Both are in the history from before the
project was public. The one that you see here begins in December, so `git log --follow -- src/corollary_sm.sv` doesn't
go back that far.) Two of them are the kind of tool the competition text asks for, for debugging and reverse
engineering: `edges` measures an unknown signal, `i2c_sniff` listens to a bus it doesn't drive. Each has a lockstep
scenario, a run in which the Verilog and the model are compared on every clock, that passes on the RTL, and theorems on
the model.

The same happened once before. The first layout had two machines at 6x4 tiles. PS/2, JTAG, WS2812, CAN, SWD and a first
USB transmitter and receiver were written after it had been signed off, and they ran unchanged on its routed netlist,
the gates of the finished layout.

## 2. The instruction words are pioasm's

pioasm is Raspberry Pi's own assembler for the PIO, the programmable I/O of the RP2040 (the chip on a Raspberry Pi
Pico), and Corollary's machines take the same instruction words. `Corollary.Proofs.Pioasm.isa` states that Corollary's
assembler gives each of 1,499 instructions the word that pioasm 2.3.1 gives it. This conformance table has every operand
value at delay and side-set 0, every jump condition to every address, and every delay and side-set value on `nop`, each
in full, not their product. Eleven shipped programs are ports from pico-examples and Pico-PIO-USB, and for each a
generated theorem states that it assembles to pioasm's words, wrap bounds and side-set directive for the upstream
source: `uart_tx`, `uart_rx`, `spi_cpha0`, `spi_cpha1`, `i2c`, `set_scl_sda`, `ws2812`, `usb_tx`, `usb_edge`,
`usb_nrzi`, `nec_rx`. All of these are checked by Lean's kernel, the part of Lean that checks proofs. They are
statements about words, not about behavior. [`docs/ISA.md`](ISA.md) lists where a Corollary machine behaves differently
from the RP2040.

## 3. A converter for `.pio` files

`tools/pio2corollary.py` turns a pioasm program into a firmware image that the host driver loads. The Manchester
transmitter and receiver of pico-examples, which Corollary doesn't ship, were converted without change and exchange
three words on the RTL (`tools/examples/`). All 44 programs in pico-examples and Pico-PIO-USB passed the converter's
check of encodings and directives, measured once on checkouts at the commits in
[`tools/pio/README.md`](../tools/pio/README.md). Of these 44, only the eleven ports and the two Manchester programs have
been run.

## 4. Other people's PIO programs

`tools/pio_random/` names 1,500 PIO files drawn at random from the 4,893 that GitHub's code search returned in December
2026, when the RTL was already fixed. (The project was renamed later. That changed names and one constant in the RTL,
and the comparison was run again after it.) `pio2corollary.py` accepts 1,415 of the 1,480 distinct programs in them,
with their instruction words unchanged. (89 of these come with a note: eight ask for joined FIFOs, lose that directive
and get four words each way, and 81 have a GPIO from 20 to 31 in the configuration of the conversion, which isn't there
and reads zero.)

An RP2040 PIO emulator written by someone else can judge 688 of those. These were loaded into the RTL through its SPI
pins and run next to the emulator, for 960 clocks each. Seven output pins, the registers X, Y, ISR and OSR and the level
of the RX FIFO are equal on every clock. That's so for 674 programs with the emulator as published, and for all 688 once
two errors in it are corrected. Autopull and autopush, with which a machine moves words from and to its FIFOs by itself,
are off in these runs, and the pin setup is generic. So they show that the machine does what a PIO does, not that a
device on the other side works. For the other 727 accepted programs the result is only that the chip has every
instruction and directive they use, but for what the notes say. [PIO_PROGRAMS.md](PIO_PROGRAMS.md) has the whole story.

## 5. A tutorial

[`docs/TUTORIAL.md`](TUTORIAL.md) writes `edges` from a blank file: program, firmware image, lockstep scenario, theorem,
run on the RTL.

## 6. Protocols that nobody planned for, as drawings

`lake exe draw prove` reads a waveform written as text (`--_abcdefgh---` is a UART frame), looks for a program that
produces it and writes a Lean theorem about it. The Lean file includes your text file as it is, and a parser in Lean
reads the drawing from it. A tool that has misread the drawing gets no proof. The theorem says that the netlists of
`src/` (the Verilog as lists of registers, operations and wires), from reset and loaded through the SPI pins, show the
drawing for every payload, for every level that the drawing leaves open and for every length of its breaks. (All inputs
are high until the machine is on.) Lean checks it, so the tool that found the program doesn't have to be trusted.
`tools/draw/judge.py` has Lean check as well that the theorem is about the file that you drew.
[`docs/DRAWINGS.md`](DRAWINGS.md) is the introduction.

* **100 protocols from a random number.** A public random number made up 100 protocols, and all 100 got their theorem.
  That was a rehearsal: generator and tool come from the same hands, and the tool had been improved on 620 protocols
  from other numbers before.
* **sigrok's list.** Three fresh agent sessions, which hadn't seen how the tool looks for programs, drew one unit for
  each of the 61 protocols on sigrok's list that do more than measure something. 29 of these drawings got a theorem in
  the first run and 44 after three additions to the tool. Nobody has compared the drawings with the standards yet, so
  these are drawings with a proof, not proven protocols. sigrok's own decoders have read them, though, and in 41 of the
  44 they find the values that we expect, 29 times with the drawing as it is
  ([`tools/draw/SIGROK.md`](../tools/draw/SIGROK.md)).
* **Pictures from tests and diagrams.** 13 drawings are made from the pictures in a test of Jane Street's
  (`tools/draw/hardcaml/`). Of 60 diagrams in WaveDrom that other people have in their repositories, picked at random,
  12 are too big for the tool and 24 of the other 48 got a theorem (`tools/draw/wavedrom/`).
* **Two chips.** One drawing can be enough for two chips, one that sends and one that listens, with a theorem about the
  pair: it was for 15 of the 22 that we tried ([`tools/draw/LINK.md`](../tools/draw/LINK.md)).
* **All waveforms at once.** For sending there's one answer for all of them. `Player.every_waveform` is about every
  waveform on a pin, of any length, with its edges on a grid of 11 clocks. It says that there are words with which six
  instructions play it, if the host works out the levels and keeps the FIFO from running dry (["And a waveform of any
  length?"](DRAWINGS.md#and-a-waveform-of-any-length)). `tools/draw/replay/` makes these words from the recording of a
  logic analyzer.

A drawing has a fixed length, except for its breaks, and its timing may not depend on the data.

## 7. Every PIO program of a kind

`lean/Pio/` defines a PIO block of the RP2040 from its datasheet, with the registers that a level passes on its way from
the pad to a machine. `Pio.every_on_pins` says that Corollary's netlists do the same, on the pins in every clock and in
the words that a host reads. After the start the host may use the FIFOs and the IRQ flags but not force an instruction,
and a read of an empty RX FIFO, whose word the datasheet leaves undefined, is left open. This is for every program that
meets these conditions:

* it uses neither autopush nor autopull, no reserved word, no `out exec` and no `mov exec`,
* only one machine runs, or no program waits for an IRQ flag or clears one,
* no instruction looks at a pin just when the two would see different levels there.

What is behind the last one? On the RP2040 the level of an input is one clock longer on its way in, or one clock shorter
with the synchronizer bypassed. What a program puts on a pin itself comes back to it after four clocks there, or after
two with the bypass. Here it comes back after one clock on GPIO 8 to 14 and after three on GPIO 0 to 7. A program that
looks at no pin needs no such condition. One that looks only at inputs does what an RP2040 does whose inputs change one
clock earlier, if the synchronizers of these pins are on there and not bypassed. But a program that reads back its own
output can give the host another word than on an RP2040 (`Pio.readback_on_pins`). Where the two differ, there is a
theorem for each case, and [`docs/ISA.md`](ISA.md) has the list and the conditions in full.

The definition was run next to the emulator of number 4 on the 688 programs that it can judge, and agrees with it in
every one of 960 clocks (`tools/pio_spec/`). That was one run for each program, and seven output pins, the registers and
the level of the RX FIFO were compared, and the received words. `tools/pio_random/theorems.py` applies the theorem to
the programs that people have put on GitHub: 1,396 of the 1,415 that the chip takes have one, 529 of them with no
condition on the run.

## What isn't there

Other protocols with similar timing, such as 1-Wire, DALI or quadrature encoders, aren't among the shipped programs. For
1-Wire and DALI there are drawings with a program and a theorem (`onewire_link` and `dali` in `tools/draw/sigrok.tsv`).
