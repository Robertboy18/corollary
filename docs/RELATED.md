# How Corollary compares to other work

A lot of this project builds on work I found while learning about chip design. Here’s what came from the RP2040, where Yosys and Lean fit in, and how other people approached the same challenge.

I used the linked project pages as they appeared on December 31, 2026. I’ve marked the cases where we actually ran the code.

| | what it is | Corollary |
|---|---|---|
| [the RP2040's PIO](#the-rp2040s-pio-and-its-tools) | small programmable machines for pins, with an assembler, examples and emulators | has the same instruction words, in a chip of its own with a model and proofs |
| [Kami, Kôika and others](#hardware-in-proof-assistants) | hardware that is written and proved in a proof assistant | has its model there and its Verilog written by hand, with a theorem that connects the two |
| [Yosys, SBY, EQY, ABC](#model-checking-and-equivalence-checking) | tools that check a property of a circuit, or that two circuits do the same | uses Yosys and ABC for the gates of the layout, and a theorem for the Verilog |
| [Hardcaml](#hardcaml-and-its-expect-tests) | Jane Street's hardware library, with tests that print waveforms | turns such a waveform into a program and a theorem |
| [sigrok](#sigrok-and-wavedrom) | software for logic analyzers, with decoders for 131 protocols | lets the decoders read its drawings |
| [AnTT](#antt) | another proof assistant | has its theorems checked there a second time |

## The RP2040's PIO and its tools

A few small machines that do nothing but move bits between pins and queues, with a tiny assembly language: that idea is
Raspberry Pi's. It's called PIO, programmable I/O, and it's in the RP2040, the chip on a Raspberry Pi Pico. Chapter 3 of
[its datasheet](https://datasheets.raspberrypi.com/rp2040/rp2040-datasheet.pdf) describes it.
[`pioasm`](https://github.com/raspberrypi/pico-sdk/tree/master/tools/pioasm) turns the text of a program into the words
that the machine reads, and [pico-examples](https://github.com/raspberrypi/pico-examples) has some for SPI, I2C, 1-Wire,
infrared remotes, LED strips, displays and more.

We kept the 16-bit instruction words, so a program from there can run on our chip too, unless it needs something that
ours doesn't have. Our assembler gives each of 1,499 instructions the same word as `pioasm`, and eleven of the programs
that we ship are from pico-examples and [Pico-PIO-USB](https://github.com/sekigon-gonnoc/Pico-PIO-USB), word for word. A
twelfth, `i2c_fast`, is derived from one of them. The rest of the machine is our own: it hangs on an SPI port and not on
a processor's bus, it has a unit for checksums, its FIFOs can't be joined, and its clock divider only takes whole
numbers. [ISA.md](ISA.md#compatibility-with-the-rp2040-pio) has the full list of differences.

How do you try a PIO program without a board? There are several emulators.

* [rp2040-pio-emulator](https://github.com/NathanY3G/rp2040-pio-emulator) by Nathan Young runs one state machine in
  Python and is made for unit tests.
* [rp2040js](https://github.com/wokwi/rp2040js) emulates a whole Pico for the Wokwi simulator, and it even runs
  MicroPython.
* [picoem](https://github.com/0x4D44/picoem) does the same for the RP2040 and the RP2350, in Rust.
* [rpipico_simple_PIO_emulator](https://github.com/sumio-morioka/rpipico_simple_PIO_emulator) is a header for C with one
  state machine.

We use the first one as a second opinion. Each of 688 programs from GitHub ran once on Corollary's Verilog and once in
this emulator, for 960 clocks and with the same input. In every clock we compared seven output pins, the registers X, Y,
ISR and OSR and the level of the RX FIFO, and at the end the received words
([tools/pio_random](../tools/pio_random/README.md)). They are all the same, for 674 programs with the emulator as
published, and for all 688 with two errors in its `mov` corrected.

An emulator tells you what a program does with the inputs that you give it. We also wanted to know it for all inputs, so
there is a theorem. For 1,396 of the 1,415 programs from GitHub that our converter accepts, the Verilog does on its pins
what the RP2040's datasheet says, as we have written it down in Lean. That's on machine 0 and without autopull and
autopush. 529 of them have no condition on the run, and 867 need it to be steady ([PIO_PROGRAMS.md](PIO_PROGRAMS.md)
says what that means, and what else is left out).

Two more projects have a goal close to ours. [fpga_pio](https://github.com/lawrie/fpga_pio) is an attempt to recreate
the PIO in Verilog, written from the specification. In its own words it is "currently incomplete, but some programs run
in simulation and on open source FPGA boards", which is more than we can say about boards. And
[pioweave](https://github.com/youprint/pioweave) writes PIO programs for you. You describe what should happen in Python,
or as a state machine in Amaranth, and the simulation of your state machine is the reference for the program. Our tool
[`draw`](DRAWINGS.md) starts from a picture of the waveform instead and ends with a theorem. A state machine can do
things that no picture of fixed length has, such as a decision that depends on what comes in.

I couldn’t find earlier proofs about PIO programs in [the sources I checked](#how-we-looked). If I missed yours, please send it my way.

## Hardware in proof assistants

A proof assistant is a language for theorems, with a small program, the kernel, that checks every proof. People have
written and verified hardware in them for a long time, and some of it goes a lot further than ours.

* [Kami](https://github.com/mit-plv/kami) is a library for Coq, for hardware in the style of the language Bluespec. Its
  authors [proved](http://adam.chlipala.net/papers/KamiICFP17/) an infinite family of multicore processors, with
  pipelined RISC-V cores and a shared memory that stays coherent, and from there a design can go on to an FPGA, a chip
  whose circuit can be loaded.
* [Kôika](https://github.com/mit-plv/koika) comes from the same group. It's a hardware language with its meaning written
  down in Coq, and [its compiler to circuits is verified](http://adam.chlipala.net/papers/KoikaPLDI20/).
* [Silver Oak](https://github.com/project-oak/silveroak), a research project at Google, designed and verified variants
  of peripherals of the security chip OpenTitan, such as the one for AES encryption, in Coq.
* [Lutsig](https://github.com/CakeML/hardware) is a verified synthesis tool for Verilog, in the proof assistant HOL4.
* [Vericert](https://github.com/ymherklotz/vericert) is a verified compiler from C to Verilog, in Coq.

With Kami, Kôika and Silver Oak you write the hardware in the language of the proof assistant, and what goes on to an
FPGA or a chip is generated from it. We did it differently. Our model is in Lean, the Verilog is written by hand after
it, and Yosys turns the Verilog into netlists (a circuit as a list of its parts and the wires between them). A theorem
says that these do what the model does, within limits that [RTL_PROOF.md](RTL_PROOF.md) names. So `src/` is ordinary
SystemVerilog, and the Tiny Tapeout flow takes it as it is. The price is that we trust Yosys to read it correctly. A
verified compiler has a theorem for its step.

And next to a family of multicore processors, ours is a very small chip. What we have added is the rest of the way to
the wire. A theorem about one of our programs starts at reset and at the SPI pins, loads the program, and says what a
pin does on every clock.

In Lean a lot is happening at the moment:

| project | what it does | next to Corollary |
|---|---|---|
| [Sparkle](https://github.com/Verilean/sparkle) | a hardware language in Lean 4 that generates SystemVerilog. For the circuits that it supports, Lean checks a theorem that the module in Sparkle's intermediate representation computes what the source computes. That doesn't cover the SystemVerilog text that is printed from it (a separate command, `#verify_emit`, reads the text back and proves it equivalent) | there the Verilog is generated, here it is written by hand and then proved |
| [Loom](https://github.com/deepai-org/lean_hw) | a hardware language in Lean 4 in which one design is there for the proofs, for the simulation and for the Verilog | the same difference |
| [Silean](https://github.com/benreynwar/silean) | a fast Fourier transform written in Lean, and proved equal to the one of mathematics up to an error bound | about a function, where our theorems are about signals over time |
| [rtllink](https://github.com/kyama17/rtllink) | turns unmodified Verilog into Lean models with Yosys, and proves for some blocks of OpenTitan that two such models are equal for all states and inputs | the closest to how we get `src/` into Lean |
| [lean-silicon](https://github.com/lfglabs-dev/lean-silicon) | a model in Lean and SystemVerilog written by hand, for a coprocessor on Tiny Tapeout. The page says that the correspondence between the two "remains future work" | the closest to our plan. This correspondence is what our theorem is about |
| [LeanHardware](https://arxiv.org/abs/2612.05355) | a paper from December 2026: a language model writes the Verilog, a parser turns it into Lean, and proofs show that it refines a specification (it does nothing that the specification doesn't allow), for most of 329 designs | many designs from benchmarks, where we have one chip and its programs |
| [mc-hammer](https://github.com/JLaumen/mc-hammer) | lets a model checker look for the answer, and Lean checks its proof | the same idea. We do it with Lean's own `bv_decide` and a SAT solver, a program that finds values that make a formula true, or proves that there are none |

## Model checking and equivalence checking

Here a solver does the proving. You write down what has to be true, and it looks for a case in which it isn't.
[Yosys](https://github.com/YosysHQ/yosys) reads Verilog and turns it into gates.
[SBY](https://yosyshq.readthedocs.io/projects/sby/en/latest/), also known as SymbiYosys, checks assertions that you
write into the Verilog, for a number of clocks or for all of them, and when one fails you get a waveform that shows how.
(58 of the 80 [other entries](#the-other-entries-of-the-competition) that we looked through have job files for it.)
[EQY](https://yosyshq.readthedocs.io/projects/eqy/en/latest/) checks that two designs are equivalent, for example that
synthesis hasn't changed what a design does. [ABC](http://people.eecs.berkeley.edu/~alanmi/abc/) is Berkeley's system
for the synthesis and verification of logic circuits, and Yosys comes with it.

We use Yosys for nearly everything that reads our Verilog. For the last step, from the Verilog to the gates in the
layout, we do what EQY is made for, with a script of our own and ABC. It compares the two circuits register by register,
and 7,894 of 7,894 comparisons are equal ([tools/netlist](../tools/netlist/README.md)). That's the word of these tools
and no theorem in Lean.

For the Verilog itself we went another way. An assertion says one thing that has to be true, and a list of them is as
complete as the person who wrote it. Our theorem compares the Verilog with a whole model instead: from reset, for every
sequence of inputs, 23 of its 24 outputs are the model's on every clock. That has gaps too, but we can name them. The
model gets the register accesses that the Verilog's own SPI port decodes, so this theorem wouldn't notice a mistake in
the port. What the port makes of one particular SPI waveform is a second theorem, and what a host then reads on MISO,
the 24th output, a third, for sessions without a read of GPIO_IN. And the model itself can be wrong. But because it's in
Lean, we can go on and prove what a program does on a wire.

## Hardcaml and its expect tests

[Hardcaml](https://github.com/janestreet/hardcaml) is Jane Street's library for designing and testing hardware in OCaml.
It has a simulator, and it writes Verilog or VHDL. [hardcaml_waveterm](https://github.com/janestreet/hardcaml_waveterm)
prints what happened in a simulation as a waveform made of characters, and [in an expect
test](https://blog.janestreet.com/using-ascii-waveforms-to-test-hardware-designs/) this picture stays in the source
file. If a later run prints another one, the test fails, and you see the difference. It's a really nice way to write
tests. [hardcaml_verify](https://github.com/janestreet/hardcaml_verify) connects Hardcaml to SAT solvers and to the
model checker NuSMV.

Our drawings look a lot like these pictures, and they are used the other way around. The picture in an expect test is
what came out of a circuit. A drawing says what should come out, with letters for the bits that can change, and `draw`
looks for a program that does it for every value of the letters.

So we took Jane Street's own pictures and tried. All 13 drawings from the test of their UART have a program and a
theorem. Five of them are about a wire between two chips, and for each of the five there's also a theorem that a second
chip with our program reads the right bits. And of the 350 pictures in their public Hardcaml repositories we played the
255 that can be played on our pins, without the clocks and buses in them: in simulation, printed in the same way, the
pins show the same text ([tools/draw/hardcaml](../tools/draw/hardcaml/README.md)).

## sigrok and WaveDrom

[sigrok](https://sigrok.org/wiki/Libsigrokdecode) is open source software for logic analyzers, and its wiki lists [131
protocol decoders](https://sigrok.org/wiki/Protocol_decoders), written in Python. (The version that we use has 130.) A
decoder goes from the wires to the message, and we go from the message to the wires. That makes it a good judge for a
question that Lean can't answer: is a drawing really the protocol that it's meant to be? The decoders read 41 of the 44
drawings from their list that have a theorem, and 42 with one of our drawings corrected
([SIGROK.md](../tools/draw/SIGROK.md#what-sigrok-says)). The library is under the GPL and isn't in this repository.

[WaveDrom](https://github.com/wavedrom/wavedrom) turns a few lines of text into a timing diagram as you know it from a
datasheet. We read the same text and look for a program. We picked 60 diagrams from GitHub at random. 12 are too big for
our tool, and 24 of the other 48 have a program and a theorem, 18 of them with the rules for reading a diagram that we
had written down before the first run ([tools/draw/wavedrom](../tools/draw/wavedrom/README.md)).

## AnTT

[AnTT](https://github.com/anthropics/rattle/tree/main/antt) is a proof assistant with another logic than Lean's, a
cubical type theory. It's a research preview, it has a fast kernel and a slow one, and its authors have translated
nearly all of Mathlib, Lean's library of mathematics, for it. We ran their translator, with a patch of ours, over our
own theorems, and both kernels accept all 1,888. So these don't hang on Lean's kernel alone. [ANTT.md](ANTT.md) says
what comes with that number: the certificates of the SAT solver are axioms there too, and for 61 steps it got another
proof than the one in the library.

## The other entries of the competition

What does everybody else do? In the last week of December 2026 we read what 113 other public entries say about
themselves, 80 of them one by one and 33 only briefly. We ran none of their code, so these are their claims, and by now
some of them will have moved on.

* 58 of the 80 repositories have job files for SymbiYosys, and 8 have files in Lean. We only counted the files, by their
  names, and didn't look at who runs the solver or what it answers. Some of the entries with files in Lean have theorems
  about their own circuit too.
* We read 25 of them most closely, the ones that looked strongest to us by what the competition asks for: flexibility,
  the protocols shown, something unique, the design and its verification, and the write-up. So the counts are about
  these 25 and not about all entries. 23 let sigrok's decoders read what their chip sends, 16 compare the netlist of the
  layout with the source, 13 have simulated it with the delays of the layout, and 12 planted at least 200 faults to see
  what their checks notice. Corollary has all four too ([VERIFICATION.md](VERIFICATION.md)).
* 15 of these 25 run 14 or more protocols that somebody else chose after the design was frozen. For our drawings
  sigrok's list did the choosing. 29 of its 61 protocols had a program and a theorem in the first run, and 44 have them
  now, after the tool had learned from the refusals.
* Nearly all 25 have a USB device or Ethernet, at least in simulation, and 12 have run on a board. Corollary has none of
  that. USB is only the signaling layer here, and nothing has run outside of a simulator.
* 17 have something to try in the browser, and 11 have a film. We have the film.

And what have we found nowhere else, in the READMEs and documents of these entries that we saved? A drawing of a
waveform that becomes a program and a theorem about the whole chip, a theorem about two chips that are joined by their
wires, and a theorem at the pins for PIO programs that strangers wrote. That's a statement about what we read, and not
about all that there is.

## How we looked

On 31 December 2026 we searched the repositories on GitHub, by name and description:

| search | repositories |
|---|---|
| `rp2040 pio formal` | 0 |
| `coq pio rp2040` | 0 |
| `rp2040 pio verification` | 2, the firmware for a stepper motor and a debug probe |
| `pio emulator rp2040` | 17 |
| `pio wavedrom` | 0 |
| `timing diagram pio rp2040` | 0 |
| `waveform pio rp2040` | 4, signal generators and oscilloscopes |
| `lean yosys netlist` | 0 |

On arXiv the query `all:"programmable I/O" AND all:RP2040` found no paper on that day. The projects in Lean come from
the searches `lean4 hdl`, `lean4 hardware` and `lean4 verilog` and from papers with Lean, Verilog and proofs in them. A
project that uses other words isn't in here. If you know one that should be, please open an issue :)
