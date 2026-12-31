# The specification of the RP2040 PIO against an emulator

What if I misread the [RP2040 datasheet](https://datasheets.raspberrypi.com/rp2040/rp2040-datasheet.pdf)? The proofs in `lean/Pio/` compare against `lean/Pio/Spec.lean`, so that mistake could carry through. As a cross-check, `check.py` runs the same programs through the Lean spec and Nathan Young’s PIO emulator.

```
pip install rp2040-pio-emulator==0.88.0      # Python 3.10 or later
tools/build_pioasm.sh
python3 tools/pio_random/fetch.py /tmp/pio   # downloads the PIO files by hash; they stay outside the repository
(cd lean && lake build Pio)
python3 tools/pio_spec/check.py /tmp/pio --out tools/pio_spec/results.tsv
python3 tools/pio_spec/check.py /tmp/pio --auto --out tools/pio_spec/results_auto.tsv
python3 tools/pio_spec/check.py /tmp/pio --scope
```

The programs are the 688 of `tools/pio_random/` that the emulator can judge, with the same configurations, FIFO words
and pad levels. "Equal" means that these are the same at the start of each of 960 clocks: seven output pins, X, Y, ISR,
OSR, the level of the RX FIFO, the program counter and the delay that is left. The received words are the same too. It
is one run for each program. Like the scripts there, `check.py` ends with an error if one of the 1,500 files is missing
or has another content, or if pioasm doesn't refuse exactly 92 of them.

| | equal in every clock |
|---|---|
| autopull and autopush (the automatic FIFO transfers) off, as in `tools/pio_random/` | 688 of 688 |
| `--auto`: autopull and autopush drawn at random, with random thresholds | 214 of 688 |

The emulator leaves out four rules of the datasheet, and `--auto` runs into them. For each of the other 474 programs the
first difference comes in a clock where one of these rules applies:

| rule | datasheet | programs |
|---|---|---|
| autopull fills the OSR in a clock without `out` | 3.5.4.2 | 360 |
| `pull` does nothing while the OSR is full under autopull | 3.4.7.2 | 54 |
| an `in` that reaches the autopush threshold stalls while the RX FIFO is full | 3.5.4.1 | 54 |
| `jmp !osre` compares with the threshold of autopull, not with 32 | 3.4.2.2 | 6 |

`--scope` runs nothing. It says how far the theorem `Pio.every_on_pins` reaches into the 1,415 programs that
`pio2corollary.py` accepts. The theorem asks for four things:

* **Every word has a meaning** in the datasheet. That's so for all 1,415.
* **No data runs as an instruction** (`out exec`, `mov exec`). That's 1,396 of them, and they meet the hypothesis on the
  words when one machine is on. 1,143 of these neither wait for an IRQ flag nor clear one, so they meet it with all
  three machines on.
* **Autopull and autopush are off.** The code around a program decides that, not its words, so the count says nothing
  about it.
* **No instruction looks at a pin just when an RP2040 would see another level there.** A level takes another number of
  clocks on its way in there: with the synchronizers on one more, or three more for what the program itself puts on GPIO
  8 to 14. 529 of the 1,396 look at no pin at all, so for them there is nothing to ask. For the others it depends on the
  pins and on what is connected to them.

A program that looks only at inputs does what an RP2040 does whose inputs change one clock earlier, if the synchronizers
of these pins are on and not bypassed (`Pio.inputs_on_pins`). One that reads back its own outputs can do something else
on the two (`Pio.readback_on_pins`).

The script also gives each of the 1,415 a random configuration. It compares the registers that `pio2corollary.py` and
the driver in `host/` make of it with `Pio.Config.chip`, the configuration of the chip in the theorems. They are the
same for all of them.

What this leaves out:

* The way in. Both sides get the same levels at the machine, and GPIO 8 to 14 come back without a delay. The registers
  between a pad and the machine (3.5.6 of the datasheet, `Pio.Inlet`) aren't run here, and the emulator has no such
  delay of its own.
* What the emulator doesn't have: IRQ flags, optional side-set, pin directions, `mov status`, joined FIFOs, several
  machines, the clock divider, instructions that the host forces. There the specification rests on the datasheet alone,
  and so do the four rules above.
* `mov` to pins and bit reversal are compared after two corrections to the emulator, which
  [`tools/pio_random/README.md`](../pio_random/README.md) describes.
* `pio2corollary.py` accepts a program that asks for joined FIFOs and leaves the join out, with a note. 8 of the 1,415
  ask for it with `.fifo`. The theorems are about FIFOs of four words each. 81 others have a GPIO from 20 to 31 in the
  configuration of the conversion, also with a note. The chip doesn't have these pins, and in the theorems they are low
  on the RP2040 as well.
