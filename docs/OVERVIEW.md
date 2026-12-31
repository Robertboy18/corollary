# Everything in this repository, and why it's there

The chip itself is about 1,000 lines of SystemVerilog. So why is the repo this big? Most of it goes into checking what those lines do, all the way from loading a program to seeing a bit change on a pin.

These counts are from December 31, 2026. The [results](RESULTS.md) link them to the runs. I’ve also included a [glossary](#glossary).

## In numbers

| | |
|---|---|
| the chip | 4 files of SystemVerilog, about 1,000 lines |
| the model and the proofs | 219 files of Lean, more than 50,000 lines. Scripts wrote more than 11,000 of these from the Verilog |
| theorems in the libraries of `lean/` | 1,888. (27 more are in files outside of the libraries: 22 in the three behind [our figures](figures/README.md) and five that help [AnTT](ANTT.md)) |
| programs that ship with the chip | 20, each with at least one theorem about its pins |
| PIO programs from GitHub | 1,480. The converter accepts 1,415 of them with their instruction words unchanged. (In eight of these it drops a directive that joins FIFOs, and for 81 it warns about a GPIO above 19 in the configuration that it used.) That says that the chip has their instructions, not that they do their job on it. 1,396 have a theorem of their own |
| drawings with a program and a theorem | 17 of our 17 examples, 100 of 100 that a script made up, 44 of 61 from sigrok's list, 13 of 13 from a test of Jane Street's, 24 of 60 from WaveDrom |
| runs in which the Verilog is compared with the model | 32, with 642,943 clocks |
| tests | 45 that run the chip in a simulator, one of them expected to fail, and 57 unit tests for the driver, the test code and the converter for PIO programs |
| Python for the tools, the tests and the driver | 48 files, more than 10,000 lines |
| the layout | 37,151 cells on 8x4 tiles, at 25 MHz |

## The chip

`src/` has the Verilog: a state machine, of which there are three, their FIFOs, the SPI port for the host, and the top
that puts these together with the registers and the pins. This is what gets built, and what the proofs are about: on
every push the netlists in Lean are made again from these files, and they have to be the ones that are here.
[DESIGN.md](DESIGN.md) says why it's like this, [ISA.md](ISA.md) what its instructions do, and
[REGISTERS.md](REGISTERS.md) how a host talks to it.

`firmware/` has the 20 programs, each as an image (the words and the configuration, for the driver), as plain words and
as a listing for people. Lean writes these files, so what a host loads is what the theorems are about.
[PROTOCOLS.md](PROTOCOLS.md) has their rates, their limits and their pins.

## The model

At the center of `lean/Corollary/` is a function: it takes the state of the chip and the levels of its inputs, and gives
the state one clock later. We wrote it before the Verilog. What is a model good for? You can run it, so it says what the
Verilog should do on every clock of a test. And you can prove things about it.

| part | what it is | why it's there |
|---|---|---|
| `ISA.lean`, `SM.lean`, `Config.lean`, `Chip.lean` | the instructions, one step of a machine, the registers, one clock of the chip | it's the definition of what the chip does |
| `Asm.lean`, `Programs/` | an assembler, and the shipped programs with the host's side and the devices on the other end of the wires | a theorem about a protocol needs all three |
| `Lanes/` | runs up to 65,536 copies of the chip at once, packed into big numbers | it makes "for all 256 bytes" cheap enough for Lean's kernel. 222 theorems are there for this, so that it can be trusted |
| `Scenarios/`, `Tick.lean` | runs that the model writes out for the tests, fixed ones and random ones | the Verilog needs something to be compared with |
| `Proofs/` | the theorems about the programs, the instructions and the assembler | see below |

These are 77 files with more than 16,000 lines.

## The proofs

| where | theorems | what they say | why we wanted them |
|---|---|---|---|
| the model, `lean/Corollary/` | 619 | The programs do their jobs: 84 theorems run the whole model of the chip. Every 16-bit word is one instruction, and the other way around. And our assembler gives 1,499 instructions the word that the RP2040's assembler gives them | a test tries a few bytes, and a theorem has all of them |
| [the Verilog](RTL_PROOF.md), `lean/Rtl/` | 681 | From reset, for every sequence of inputs, 23 of the 24 outputs of the Verilog are the model's in every clock. The model gets the register accesses that the Verilog's own SPI port decodes. What the port decodes and what a host reads on MISO are theorems of their own, for one exact SPI waveform. The one about MISO needs a whole session without a read of GPIO_IN: with one such read in it, it says nothing about the session's other reads either. Every shipped program does its job from the SPI pins on | without it all the other theorems would be about a model and not about a chip |
| [drawings](DRAWINGS.md), `lean/Wave/` | 361 | If one evaluation succeeds, the pins show a drawing once, for every value of its letters. The same drawing again and again, and two chips on its wires, take further checks. (When it repeats, the next frame can cut off clocks at the end in which every output is at rest.) One program plays every waveform on a pin, of any length, in steps of 11 clocks, if the host keeps up | so that a tool can prove something about a program that nobody has seen before |
| [PIO programs](PIO_PROGRAMS.md), `lean/Pio/` | 225 | The chip does what the RP2040's datasheet says, for every PIO program that meets a few conditions | so that the programs of strangers can have a theorem too |
| `lean/KernelProofs.lean` | 2 | Two of our first theorems about the UART, as special cases of a later one | they have a target of their own that CI, GitHub's run on every push, builds in seconds |

Together that's 1,888 theorems. Most of the ones about a protocol have one transaction at one clock divider, for every
value of its bytes. 244 of the 681 about the Verilog are written by scripts, one for each register, each signal between
two parts and each address that a host can write to, and Lean checks their proofs like all the others. The scripts are
in `tools/rtl/`, together with the ones that turn the Verilog into Lean, compare the result with what Yosys says in
another format, and play the theorems in a simulator. The build also makes a list of the axioms, the statements that are
taken without a proof, and fails if there is one that we haven't named ([VERIFICATION.md](VERIFICATION.md)).

## The drawing tool

If you know what the signal should look like, try [`draw`](../tools/draw/README.md). You type the waveform, the tool looks for a program and Lean checks the result. I wanted to see how well that worked on examples other people picked.

| pictures | what came out | what we wanted to know |
|---|---|---|
| [our examples](../tools/draw/README.md) | 17 of 17 have a program and a theorem | how do you draw a UART, an I2C write or a display? |
| [100 protocols from a public random number](../tools/draw/REHEARSAL.md) | 100 of 100 | does it work for protocols that nobody chose? |
| [the list of protocols in sigrok](../tools/draw/SIGROK.md), software for logic analyzers | 29 of 61 in the first run, 44 after the tool had learned from it | does it work for protocols that people use? |
| [sigrok's decoders](../tools/draw/SIGROK.md#what-sigrok-says) | they read 41 of these 44 | are the drawings the protocols that they're meant to be? |
| [a test of Jane Street's UART](../tools/draw/hardcaml/README.md) | 13 of 13 drawings. And in simulation the chip plays the one-bit signals of 255 of the 350 pictures in their public repositories, all but the clocks | can it use the pictures that hardware people have in their tests already? |
| [diagrams in WaveDrom](../tools/draw/wavedrom/README.md) | 24 of 60, and 12 of the 60 are too big for it | and the ones in datasheets? |
| [two chips on one drawing](../tools/draw/LINK.md) | 15 of 22, and 11 of these with a clock for each chip | do the sender and the listener understand each other? |
| [recordings](../tools/draw/replay/README.md) | one program of six instructions plays every waveform on a pin, in steps of 440 ns, if the host works out the levels and keeps up | can it repeat what a logic analyzer has seen? |
| [a device with an address](DRAWINGS.md#only-if-the-address-matches) | ten pictures, and a theorem about every sequence of them | can it answer only when it's called? |

## Other people's PIO programs

The chip takes the same instruction words as the PIO, the programmable I/O of the RP2040 on a Raspberry Pi Pico. That's
only worth something if existing programs really run.

| part | what it is | why it's there |
|---|---|---|
| [`tools/pio2corollary.py`](../tools/README.md) | turns a `.pio` file into an image for the driver, or says what the chip doesn't have | nobody wants to rewrite a program that works |
| [`tools/pio_random/`](../tools/pio_random/README.md) | 1,500 files from GitHub, picked at random, with 1,480 different programs: 1,415 are accepted, with their instruction words unchanged (89 with a note, on a directive for joined FIFOs that is dropped or on a pin above GPIO 19 in the configuration of the conversion), 688 ran next to an emulator of the RP2040, and 1,396 have a theorem | so that we don't choose the examples ourselves |
| [`tools/pio_spec/`](../tools/pio_spec/README.md) | scripts that run our description of the PIO, `lean/Pio/Spec.lean`, next to the same emulator | the theorems are only as good as this description |
| [`tools/pio/`](../tools/pio/README.md) | the sources of the eleven shipped programs that are ports, and what the RP2040's assembler makes of them | so that anybody can check that they're the same words |
| `tools/examples/` | two more programs from pico-examples, a transmitter and a receiver for Manchester code, turned into images and run on the Verilog | it shows how to bring in a program of your own |

## Everything else that we checked

A theorem about the Verilog trusts the program that reads the Verilog, and it says nothing about gates and delays. So
there's a second line of checks, and most of them are there to find out how good the others are.

| check | result | why it's there |
|---|---|---|
| [the Verilog next to the model](VERIFICATION.md#how-it-is-checked), in a simulator | no difference in the 32 runs, in 320 random ones with 14,351,820 clocks, and in 2,000,000 single clocks from random states | a simulator reads the Verilog in its own way |
| [the theorems, played](RTL_PROOF.md) in a simulator | 37 of 37 | does a theorem say what we think it says? |
| [the gates of the layout against the Verilog](../tools/netlist/README.md) | 7,894 of 7,894 comparisons are equal | the proofs end at the Verilog, and the layout is made of gates |
| [the 32 runs with the layout's delays](../tools/netlist/README.md#with-the-delays-of-the-layout) | no difference, on slow silicon and on fast silicon | the right circuit can still be too slow |
| [5,110 planted faults](../tools/netlist/README.md#how-good-is-the-evidence) | 4,744 change something in some state, which can be one that no run gets to. The 32 runs find 62 % of these, and all the checks together find all | what would our tests miss? |
| [AnTT](ANTT.md), another proof assistant | both of its kernels accept all 1,888 theorems | Lean's kernel is a program too, and could have a bug |
| [two reviews of everything](ISSUES.md) by AI agents in November, and two more after the fixes | each finding with what became of it | somebody should read this who didn't write it |

## The tests

45 tests run the chip in a simulator: the 32 runs from above, four of the SPI port, and nine of the driver. They also
run on the gates of the finished layout. One of them is expected to fail: the SPI port reads a second command out of a
transaction that's too long (R1 in [ISSUES.md](ISSUES.md#bugs-and-problems-found-while-fixing)). The 57 unit tests are
in two files in `test/`: 26 are about the driver and the test code, and 31 about `pio2corollary.py`. Some of the tools
have tests of their own next to them, and those aren't counted here. `test/coverage/` measures how much of the Verilog
they reach (every statement), and `test/tick/` has the single clocks from random states, with twelve bugs that this test
has to find.

On every push the workflows in `.github/workflows/` run the tests and the proofs, make the generated files again and
compare them with the ones that are here. If the design or one of its checks changes, they also make the layout again,
which takes hours. [BUILDING.md](BUILDING.md) has the commands to do all this yourself.

## To use the chip

`host/` has the driver for the Tiny Tapeout demo board, in MicroPython, and a stand-in for the board, so that the driver
can be tested without one. `examples/` has [three scripts](../examples/README.md): send a line, scan an I2C bus, and
load a program. [TUTORIAL.md](TUTORIAL.md) adds a protocol from scratch, and [info.md](info.md) is the page for the
datasheet, with the parts to connect.

None of it has run on a board yet, because there is no chip so far.

## The layout

The Tiny Tapeout flow turns the Verilog into the geometry of a chip, for the process SG13CMOS5L of the factory IHP. The
layout has 37,151 cells, of which 2,584 are flip-flops, on 8x4 tiles, and they fill 42.4 % of the area. It meets 25 MHz
on slow, typical and fast silicon, and it passes all 10 checks that a design has to pass before Tiny Tapeout takes it.
`src/config.json` has the settings, and [RESULTS.md](RESULTS.md) the numbers of this layout and of the ones before it,
including those that didn't work out. The one with a fourth state machine [was one of
these](DESIGN.md#how-many-machines).

## The pages

[README.md](README.md) lists them all. If you read only one, take [DRAWINGS.md](DRAWINGS.md). For what you have to take
on trust there's [VERIFICATION.md](VERIFICATION.md) and [the list for the proof](RTL_PROOF.md#what-it-trusts).
[RELATED.md](RELATED.md) says how all of this compares to what others do, and [AI.md](AI.md) who did the work: AI
agents, at the author's direction. The figures come from [a script](figures/README.md) that reads their numbers from the
results in this repository.

## Glossary

| word | what it means here |
|---|---|
| ACK, NAK | the answer that the other side has got the data, or that it hasn't |
| autopull, autopush | with these a machine fetches its next word, or hands one over, by itself after a set number of bits |
| axiom | a statement that is taken without a proof. Lean's logic has three, and the proof about the Verilog adds one for each certificate of a SAT solver |
| bit stuffing | extra bits that a sender puts in after a run of equal ones, so that the receiver can keep in step |
| `bv_decide` | Lean's command for questions about bits. It asks a SAT solver, and compiled code checks the certificate |
| certificate | what a solver writes down so that somebody else can check its answer |
| CI | continuous integration: GitHub runs the tests and the proofs on every push |
| clock | one period of the chip's 25 MHz clock, 40 ns |
| corner | a combination of silicon, voltage and temperature: slow, typical or fast |
| CRC | a checksum at the end of a message. The chip has a unit that computes it while the bits go by |
| divider | makes a machine slower: with divider 3 it takes a step every third clock |
| DRC, LVS | the checks of a layout: does its geometry follow the rules of the factory, and is it still the circuit that was asked for? |
| execution cycle | one step of a machine, so one clock at divider 1 |
| FIFO | a small queue of words. Each machine has one in each direction: TX for what the host sends, RX for what it reads |
| flip-flop, register | the part of a circuit that keeps a bit, or several, from one clock to the next |
| FPGA | a chip whose circuit can be loaded, so that one can try a design before it's made |
| gates, cells | the small building blocks of a chip, such as a NAND |
| GF(2) | arithmetic with 0 and 1 in which adding is XOR. It's the reason why [nine runs can decide all 256 bytes](DRAWINGS.md#how-can-nine-runs-cover-256-bytes) |
| hardening, flow | the way from Verilog to the geometry of a chip, and the programs that do it |
| host | whatever sits at the SPI port and tells the chip what to do: a microcontroller, or a test |
| kernel | the small part of a proof assistant that checks every proof |
| Lean | a proof assistant, and the language that the model and the proofs are written in |
| listener, sniffer | a program that only reads the wires |
| loopback | a run in which the chip reads what it sends itself |
| Mathlib | Lean's library of mathematics. The proofs here don't use it |
| MISO, MOSI, SCK, CS_n | the four wires of SPI: data from the chip, data to the chip, the clock and the select line |
| model | the chip as a function in Lean |
| netlist | a circuit as a list of its parts and of the wires between them |
| open drain | the chips on a wire only pull it low or let go of it, and a resistor, the pull-up, makes it high. I2C works like this |
| OSR, ISR | the two shift registers of a machine, for the bits that go out and for those that come in |
| payload | the bits of a frame that can be anything |
| PDK | the files of the factory for its process: the cells, their delays and the rules for the geometry |
| PIO, `pioasm` | the programmable I/O of the RP2040, and its assembler |
| proof assistant | a language for theorems and proofs, with a kernel that checks them |
| RTL | register transfer level, the Verilog as we wrote it, before a tool makes gates of it |
| SAT solver | a program that looks for values that make a formula true, or proves that there are none. ABC and Z3 answer questions of this kind too |
| scenario | a run that the model has computed, for the Verilog to be compared with |
| SDF | the file format for the delays of a layout |
| setup and hold | how long a signal has to be there before and after the moment when somebody looks at it |
| side-set | an instruction of a machine can change some pins on the side while it does something else |
| sigrok | open source software for logic analyzers. Its decoders turn levels into messages |
| simulator | a program that runs Verilog. Here it's Icarus Verilog, and Verilator for the coverage |
| state machine | one of the three small processors on the chip that run the programs |
| tile, Tiny Tapeout | Tiny Tapeout puts many small designs on one chip and sells the area in tiles. This one takes 8x4 |
| Yosys, ABC | open source tools that turn Verilog into gates and compare circuits |
