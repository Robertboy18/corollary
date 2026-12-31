# Other people's PIO programs

Corollary uses the Raspberry Pi Pico’s PIO instruction encoding. I wanted to know how far that gets you with programs people actually use. So we tried GitHub examples against an emulator and checked what we could prove about them.

We sampled 1,500 files. After removing copies of official examples, 1,480 distinct programs remained. The converter accepted 1,415 with unchanged instruction words. It dropped a FIFO join directive in eight cases and warned about GPIOs above 19 in 81. Corollary supports neither feature.

What can we prove beyond conversion? For 1,396 programs, [the pins match the datasheet model](#next-to-the-datasheet) on machine 0 with autopull and autopush off and up to four words preloaded. The host then uses only FIFOs and IRQ flags, with no forced instructions. Empty RX reads are unspecified. In 867 cases, the proof also requires both chips to see the same level whenever the program samples a pin.

![1,480 programs, 1,415 are accepted with their instruction words unchanged, 688 can run next to an emulator, and 688 are equal to it in everything that was compared. 1,396 have a theorem](figures/pio_corpus.svg)

The programs that come with Corollary are in [PROTOCOLS.md](PROTOCOLS.md).

## Next to an emulator

[`tools/pio2corollary.py`](../tools/pio2corollary.py) turns a `.pio` file into an image that the driver loads, and it
accepts 1,415 of the 1,480 programs. Then the chip has every instruction and directive of the program, except for what a
note says, and the instruction words stay as they are. 89 come with a note. The eight that ask for joined FIFOs, six for
sending and two for receiving, lose that directive and get four words each way. The other 81 have a GPIO from 20 to 31
in the configuration of this conversion, where every group of pins starts at GPIO 0. Such a GPIO reads zero here and
ignores writes, and the note doesn't say whether the program gets there when it runs.

688 of the 1,415 can run next to an RP2040 emulator that somebody else wrote. Each of them ran once on the simulated
Verilog, for 960 clocks, with one set of words and input levels.

We compared seven output pins, the registers X, Y, ISR and OSR and the level of the RX FIFO on every clock, and the
received words. For all 688 programs these are the same as in the emulator, once two errors in the emulator are
corrected (for 674 with the emulator as published). Autopull and autopush are off in these runs too, and the other 727
programs weren't run.

What does that show? An output pin moves in 302 of the runs. The pin setup is generic, so they show that a machine does
what a PIO does, not that a display lights up. [The table](../tools/pio_random/results.tsv) has all 1,480 programs,
refusals included.

## Next to the datasheet

There's a theorem about PIO programs in general as well. We wrote down what the RP2040's PIO does, from its
[datasheet](https://datasheets.raspberrypi.com/rp2040/rp2040-datasheet.pdf), and `Pio.every_on_pins` says that Corollary
does the same on its pins, in every clock, for every program without autopull and autopush that meets [a few more
conditions](ISA.md#compatibility-with-the-rp2040-pio).

One of them is about the run. On the RP2040 the level of a pin takes another number of clocks to reach the program, so
the two chips see the level that a pin had at different times. A run is *steady* if both see the same level there
whenever an instruction looks at a pin, and then Corollary does the same. A program that looks at no pin is always
steady. One that reads back a pin it has just changed may not be, and there is a theorem with such a program
(`Pio.readback_on_pins`). In numbers:

| a program sees | on the RP2040 | here |
|---|---|---|
| a new level on an input | after three clocks | after two |
| what it drives itself | after four clocks | after one on GPIO 8 to 14, after three on GPIO 0 to 7 |

(With its input synchronizer bypassed the RP2040 needs one clock for an input and two for an output of its own.)

And this theorem applies to nearly all the programs from GitHub. 1,396 of the 1,415 that the converter accepts use no
reserved word and don't run data as an instruction. [For each of
these](../tools/pio_random/README.md#a-theorem-for-each-program) Lean has checked a theorem about its own instruction
words, on machine 0 and for every configuration of the chip without autopull and autopush. The host may put up to four
words into the FIFO before it switches the machine on. After that it may write to the TX FIFOs, read the RX FIFOs, set
and clear IRQ flags and wait, in any order, but it forces no instruction. The words that it reads are the same too. Only
for a read of an empty RX FIFO the theorem says nothing, because the datasheet leaves that word undefined. The FIFOs
have four words each way and GPIO 20 to 31 are low, on both sides and also for a program that asks for something else.
529 of the programs look at no pin, so there is no condition on the run. For the other 867 the theorem holds if the run
is steady.

We haven't compared any of this with a real RP2040.

[FLEXIBILITY.md](FLEXIBILITY.md) has seven answers to the question of how far all of this goes, and most of the checks
can be rerun.
