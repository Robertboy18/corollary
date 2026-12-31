# Other people's PIO programs

Can you take a PIO program someone wrote for a Raspberry Pi Pico and run it on Corollary? Here’s how we sampled GitHub files, compared simulations with an RP2040 emulator and checked individual programs in Lean.

`files.tsv` names 1,500 PIO files drawn at random from the 4,893 that GitHub's code search returned on 2026-12-24. Files
that are identical to one in pico-examples or Pico-PIO-USB were left out of the draw. The RTL, the Verilog in `src/`,
was fixed before it: the state machines and FIFOs last changed on 2026-10-11, the rest of `src/` on 2026-11-10. On
2026-12-26 the project's new name went into `src/`, with one comment and the constant that the ID register returns. The
comparison was run again after that, and `results.tsv` came out the same.

```
pip install rp2040-pio-emulator==0.88.0      # Python 3.10 or later
tools/build_pioasm.sh
python3 tools/pio_random/fetch.py /tmp/pio   # downloads the files by hash; they stay outside the repository
python3 tools/pio_random/compare.py /tmp/pio # writes results.tsv
```

A missing file might leave the program count unchanged if another file contains the same program. So all three scripts check the hashes and require 1,500 distinct files in `files.tsv`. `compare.py` and `theorems.py` also expect exactly 92 assembler refusals.

`compare.py` runs `tools/pio2corollary.py` on each program. For accepted programs the emulator supports, the driver in `host/` loads the RTL over SPI. Nathan Young’s RP2040 PIO emulator runs alongside it. Both start with the same four TX words and see the same random levels on eight pins after a two-clock synchronizer delay.

| | |
|---|---|
| files | 1,500 |
| distinct programs in them | 1,517 |
| distinct programs, without copies of the official examples | 1,480 |
| accepted by `pio2corollary.py`, with their instruction words unchanged | 1,415 |
| of these, the emulator can judge, so they were run | 688 |
| equal in every clock | 688 (674 with the emulator as published) |

`results.tsv` has one row for each of the 1,480 programs, also for the 65 that `pio2corollary.py` refuses. A row names
the first file in the list that has the program, and 1,041 of the 1,500 files have a row. The other 459 are these:

| files without a row in `results.tsv` | |
|---|---|
| assembler refusals: pioasm itself doesn't accept the file, because it needs an RP2350 or has something else in it that pioasm takes for an error | 92 |
| every program in the file is also in an earlier file of the list | 214 |
| every program in the file is a copy of an official example, from pico-examples or Pico-PIO-USB | 151 |
| the file has programs of both kinds, and no others | 2 |

`compare.py` and `theorems.py` count this again on each run and print it. 37 of the 1,517 programs are copies of
official examples, inside of other files. The scripts recognize a copy by its instruction words. `official.json` has
those of all programs in pico-examples and Pico-PIO-USB, and
[`THIRD_PARTY_NOTICES.md`](../../THIRD_PARTY_NOTICES.md) has the copyright lines of the files that they come from.

What "accepted" means: the chip has every instruction and every directive of the program, except for what a note says,
and it gets the instruction words that pioasm gives, unchanged. The count says no more than that. It doesn't say that a
program runs here, or that it does what its author wanted. 89 of the 1,415 come with a note from `pio2corollary.py`, on
something that the chip doesn't have:

* Eight ask for joined FIFOs, six with `.fifo tx` and two with `.fifo rx`. This directive is dropped, and they get four
  words each way. Three of the eight are among the 688.
* 81 get a warning about a GPIO from 20 to 31, which reads zero here and ignores writes. The warning is about the
  configuration of this conversion, in which every group of pins starts at GPIO 0, and it doesn't say that the program
  gets to such a pin when it runs. 67 of the programs have a `wait` for one by its number. For the other 14 it depends
  on the pins that you choose: 12 have a `wait` for a pin that is 20 or more behind the first IN pin, and two have 32
  OUT pins. One of the 81 is among the 688.

What "equal" means: seven output pins, the registers X, Y, ISR and OSR and the level of the RX FIFO are the same in each
of 960 clocks, and so are the received words. It is one run for each program, with one set of words and levels.

What it leaves out:

* The other 727 accepted programs, which the emulator can't judge: IRQ flags, optional side-set, pin directions and a
  few more. The column `equal` gives the reason. For these the result is only that every instruction and directive is
  one that the chip has, but for what the notes say.
* Autopull and autopush, the automatic transfers between the FIFOs and the shift registers. They are off here, whatever
  the program's author meant: the emulator refills the OSR only when an `out` needs it. The chip's own differences from
  the RP2040 are in this area too; [`docs/ISA.md`](../../docs/ISA.md) lists them.
* The device on the other side, and the author's pin setup. The setup is generic, so this checks that the machine does
  what a PIO does, not that a display lights up.

Version 0.88.0 of the emulator has two errors in `mov`: `mov pins` writes all pins from 0 instead of the OUT pins, and
bit reversal (`::`) is ignored. `compare.py` reports both numbers, with the emulator as published and with these two
corrected from the RP2040 datasheet.

## A theorem for each program

One run is a sample, and half of these programs have none, because the emulator can't judge them. But there is also a
theorem about every PIO program of a kind. `lean/Pio/Spec.lean` has a PIO block of the RP2040 as the datasheet describes
it. `Pio.runsAlike` says that Corollary does the same with a program, if each of its words has a meaning there and none
of them runs data as an instruction. `theorems.py` applies it to the programs above, one by one:

```
(cd lean && lake build Pio)
python3 tools/pio_random/theorems.py /tmp/pio /tmp/pio-lean     # compares with theorems.tsv, in about 80 seconds, with two Lean processes of 1.6 GB
python3 tools/pio_random/test_theorems.py                       # does it notice a lost file or a changed table? With made-up files, a minute or two
```

The last line of each Lean file is the axiom check of our libraries (does a theorem take something for granted that it
shouldn't?), with every theorem of the file by its name. The script ends with an error if Lean finds fewer theorems than
it has written, if the programs aren't those of `results.tsv`, or if the table comes out different from the one that is
here. It writes its own table next to the Lean files, as `GitHub.tsv`, and never the one that is here, so a second run
fails like the first. This isn't in the workflows on GitHub, because the programs aren't in this repository: the table
is from a run of its own.

What the `lean` workflow runs is `test_theorems.py`. It makes 1,500 small files, with a shell script in place of pioasm,
and then one thing is wrong at a time:

* a file that pioasm refuses isn't in the list, or one that has only copies,
* pioasm refuses 91 files or 93,
* a program is missing in one of the two tables,
* a theorem is missing in the Lean file.

Each time `theorems.py` has to fail and say why.

| | |
|---|---|
| accepted by `pio2corollary.py`, with their instruction words unchanged | 1,415 |
| with a theorem that Lean has checked | 1,396 |
| of these, with no condition on the run, because no instruction looks at a pin | 529 |
| of these, with the condition that the run is steady (below) | 867 |
| without a theorem, because an instruction runs data (`out exec`, `mov exec`) | 19 |

The theorem starts at reset, at the SPI pins of the Verilog. The host loads the program into machine 0, with any pins,
any whole clock divider from 1 on, any shift directions and any start address, and up to four words into the FIFO, and
switches the machine on. The configuration has to be one that the chip has, with autopull and autopush off. The FIFOs
aren't joined, also for the eight programs that ask for it. GPIO 20 to 31 are low on both sides, because the chip
doesn't have them ([ISA.md](../../docs/ISA.md#compatibility-with-the-rp2040-pio) has the other limits).

From then on the host may write to the TX FIFOs, read the RX FIFOs, set and clear IRQ flags and wait, in any order and
as often as it wants. The theorem says nothing about a host that does something else after the start, such as forcing an
instruction or changing the configuration. For all of these sessions the RP2040's datasheet says what a PIO block does in
every clock, whatever is at the inputs. If the run is steady, the Verilog has the same levels on its output pins in
every clock, and the host reads the same words. What it gets from an empty RX FIFO is undefined in the datasheet, and
the theorem leaves it open.

A run is steady if the machine in the RP2040 and the one in Corollary see the same level on a pin whenever an
instruction looks at it. A level needs another number of clocks on its way in there, so the two see what was at the pin
at different times ([ISA.md](../../docs/ISA.md#compatibility-with-the-rp2040-pio) has this in full). The pin may change
at any time, as long as both see the same. That's enough for the theorem, which says nothing about a run that isn't
steady. Whether a run is steady depends on the pins and on the device that is connected to them, so for these 867 it has
to be looked at in each use.

What it leaves out:

* A real RP2040. The other side is our reading of the datasheet in Lean. It agrees with the emulator in all 688 runs
  above (`tools/pio_spec/`), and nobody has put it next to the silicon.
* Autopull and autopush, which are off here as well, whatever the program's author meant. That is a setting around the
  program and not in its words.
* The other two machines. One machine runs, so a program that waits for an IRQ flag of a second one gets it only from
  the host.
* What the author wanted the program to do. The theorem says that it does the same on both chips.

These programs belong to many people and have many licenses, or none. So neither their code nor their instruction words
are in this repository. [`theorems.tsv`](theorems.tsv) has the hash of each file, where it was found, the name of the
program, how many words it has and which theorem it got, and the Lean files stay outside, like the sources.
