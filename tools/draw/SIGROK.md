# Every wire in sigrok's list

I wanted a list of protocols I didn’t pick myself. At commit `71f4514`, sigrok’s libsigrokdecode had 130 decoders. Of those, 67 read signals directly (`inputs = ['logic']`). The others take another decoder’s output.

For this test an agent drew each protocol, then `draw` got one attempt to find a program and generate a proof. No one wrote the programs by hand.

## Terms

These are the rules, written before the first run, together with the pictures.

* **All 67**, so there is nothing to choose. A decoder that only measures something is listed as such.
* **Who draws.** Three fresh agent sessions, each with an empty context, drew a third of the list each. They had
  [`README.md`](README.md), the example pictures, sigrok's decoders and what they know of the standards. They hadn't
  seen the planner, couldn't run it, and were told to draw what the protocol says and not what might be easy. The brief
  is [`sigrok/BRIEF.md`](sigrok/BRIEF.md).
* **One complete unit** of each protocol (a frame, a word, a command) at real bit times for the 25 MHz clock, and
  everything that varies is a letter. `fixed` is a message without letters, for protocols whose timing depends on the
  data.
* **One run** of `draw prove` and of Lean for each picture, 1,800 seconds each. No picture and no line of the tool is
  changed before it.
* **Pass**, **refused** and **failed** mean the same as in [`TRIAL.md`](TRIAL.md).

A pass says that the chip does what is drawn. Whether the drawing is the protocol is a question for a reader, and
`sigrok/` has all of them. No person has compared them with the standards so far, but [sigrok's own
decoders](#what-sigrok-says) read 41 of the 44 that have a program. So the numbers below count drawings that have a
proof, and each drawing is one unit of its protocol, sometimes with a fixed message: the one for `can` is a single
frame, and its theorem is about that frame.

## What came out

| | first run | second round, below |
| --- | --- | --- |
| pass | 29 | 44 |
| refused | 31 | 16 |
| a program, but no answer from Lean | 1 | 1 |
| only a measurement, nothing to draw | 6 | 6 |

`sigrok.tsv` has a line for each of the 67: the number of instructions, how many waveforms and payloads the theorem
covers, and the reason for every refusal.

The 29 of the first run are `caliper`, `can`, `dali`, `em4100`, `em4305`, `i2c`, `i2s`, `ir_irmp`, `ir_rc5`, `ir_sirc`,
`lfast`, `mdio`, `miller`, `onewire_link`, `ook`, `pjdl`, `ps2`, `pwm`, `rc_encode`, `rgb_led_ws281x`, `sdq`, `sle44xx`,
`spdif`, `spi`, `st7735`, `stepper_motor`, `tlc5620`, `uart` and `usb_signalling`.

They aren't all small. The picture of the 1-Wire link layer leaves so much of the line open that its theorem covers
2^6751 combinations. That is one evaluation with 6,752 runs next to each other, and it took Lean 12 minutes and 35 GB,
on a machine that was busy with other things.

The run was interrupted once. The picture of `cec` leaves 70,000 clocks of an input open. Each of them is a run of its
own, and that used up the 48 GB that the whole job had. The pictures without an answer were then run with the same build
of the tool, and `cec` came to the same end when it was alone, so it counts as refused. The three largest pictures
needed more than the 16 GB that Lean had at first, and got a second try with 48 GB. That was enough for `onewire_link`
and `sle44xx`. For `sda2506` it wasn't: with 32,517 runs next to each other Lean needs more than that, although the tool
itself does the same check with 17 GB.

## A second round

The reasons for the refusals said what the planner, the part of the tool that looks for programs, couldn't do. So it
learned three things, and no picture was changed:

* If the chip only sends, the host can work out every level itself, and one instruction plays them (`draw play`). That
  is how `morse`, `flexray`, `qi` and `ir_nec` work now. The theorem is the same, but the coding is done by the host and
  not by the program.
* More than five pins can get their first levels and directions before the frame begins.
* A line without payload bits can be let go for a while.

44 of the 61 have a program and a theorem after that. This isn't a blind result any more, because the planner was
changed after it had seen where it failed. It says how many of the refusals were about the planner and not about the
chip. The Lean files of the pictures that had passed before were still the same then, byte for byte.

The files have another form by now: they include the picture file, Lean reads it itself, and 27 of the 44 have a second
theorem, about any number of frames ("And the next frame?" in
[`docs/DRAWINGS.md`](../../docs/DRAWINGS.md#and-the-next-frame)). The programs are still the same for all 44, and we had
Lean check all 44 files again in the new form, each with the second file that `judge.py` writes.

One of them, `dcf77`, lasts 16 seconds, which are 405 million clocks. Lean gave up on it at first, because what the
kernel (the part of Lean that checks proofs) does counts towards Lean's heartbeat limit, its limit on work. Without the
limit it passes, after 12 minutes of processor time, and with `frames` in the file after 19. The tool now lifts the
limit in the files for such long pictures.

With 11 of the 27 that have `frames` the next frame cuts nothing off in the sessions of this theorem. With the other 16
a host that sends its next word early can cut off the end of a picture. These are only clocks in which every output is
at rest, but a protocol may need them: in `can` the end of frame and the intermission are among them, and in `ir_sirc`
most of the pause after the command. So there the host has to wait until the picture is over. The last column of
`sigrok.tsv` has the numbers for each picture, in the form that [`README.md`](README.md) explains.

What is left:

* More than 32 instructions the way the planner writes them: `ac97` (512), `am230x` (223), `sae_j1850_vpw` (109),
  `t55xx` (46), `cjtag` (44), `sdcard_sd` and `usb_power_delivery` (36), `microwire` (34).
* Lines that don't fit its rules: `ieee488` has eight data lines that are also at a constant level, `maple_bus` has two
  lines that are clock and data in turn, and `mcs48` and `z80` have a bus together with address lines that behave
  differently.
* `wiegand` shows each of its 26 bits on two lines. That makes 52 bits to send, and the planner packs at most 32.
* `swd` leaves no clock in which a loop counter could be set. For `swim` there is a program that shows the picture but
  gives the host the wrong word, and the check notices it.
* `cec` still needs more than 48 GB in the tool, and `sda2506` in Lean.

None of this says that the chip can't do these protocols, only that this tool doesn't get to a theorem for them.

`python3 judge.py sigrok <directory> --jobs 1` runs all of it again. It needs 35 GB for `onewire_link` and 39 GB for
`sle44xx` (24 GB without `frames`), and more than 48 GB for `cec` and `sda2506`.

## What sigrok says

Lean checks that the pins carry the drawing. Is the drawing also the protocol? That is a different question. The theorem
can't say whether somebody drew the right thing, but the list comes from a program that reads these protocols. So we
asked it.

For each of the 44 drawings that have a theorem `decode/decode.py` picks 100 random values for the letters, makes the
levels of the drawing from them, and plays these to sigrok's decoder for this protocol. The decoder has to say what the
letters mean, in the right order and without the warnings that we ruled out. An address has to come out as this address,
for example, and a parity bit has to be right. The levels come from the drawing here and not from the chip: that the
chip's pins show them is what the theorem says.

So what exactly does "read" mean? For each drawing `decode/cases.py` computes from the letters what the decoder has to
print. A value is read if the decoder prints all of it, each kind of annotation in this order, and none of the warnings
that the case names as `never` (18 of the 41 below have some). It may print more than that, and nobody looks at the rest
(only in `ook` and `usb_signalling` no other bit may come before or in between). A decoder isn't the standard either:
the one for I2C, for example, doesn't check how long a level lasts. And four of the drawings are one fixed message
(`can`, `ir_nec`, `ir_sirc` and `morse`), so there the 100 values are 100 times the same.

| | drawings |
| --- | --- |
| read, all 100 values | 41 |
| not read | 3 |

The three that it doesn't read, and why:

* **`rgb_led_ws281x`: our drawing is at fault.** A one is high for half of the bit in it. The datasheet of the LED
  allows that, but the decoder wants more than half. `decode/corrected/rgb_led_ws281x.txt` has other times (0.72 µs high
  of 1.2 µs), sigrok reads all 100 values of it, and it has a program and a theorem too (6 instructions, for all 2^32
  values). The drawing in `sigrok/` stays as it was, because the numbers above are about that one.
* **`em4305`: the decoder doesn't know this command.** It takes commands with 50 or 57 bits apart, which are logging in
  and writing a word. The drawing reads a word.
* **`lpc`: the decoder counts one clock too many** for START when LFRAME# is low for a single clock, however the lines
  are timed, and then everything behind it is off by one.

With the corrected drawing it's 42 of 44. How were the 41 played?

* 29 as they are, once each, with random values for all letters that the host doesn't work out from others.
* 6 with something added, or more than once. `dcf77` begins in the middle of a minute and got the seconds before it.
  `em4100` ends after the version number and got the rest of the tag. The device's answer in `onewire_link` is only
  drawn where the chip looks, so it got a pulse. `graycode`, `pwm` and `spdif` were played twice, because these decoders
  wait for what comes next, and `spdif` with a fixed right subframe behind each. Three of these didn't get all values
  either: `dcf77` only got times that a day has, `pwm` the 31 widths that its drawing names, and `spdif` samples that
  are marked as valid.
* 6 with some values left out: `caliper`, `i2c`, `lfast`, `qi`, `seven_segment` and `usb_signalling`. These are values
  that the protocol doesn't have or that the decoder can't show.

[`decoded.tsv`](decoded.tsv) has a row for each of the 44, with a remark for these 12. (`ir_irmp` and `ook` have one,
too, but it's only about the decoder's words.) `decode/cases.py` has all of it, with what the decoder has to say for
each drawing.

Where the protocol has a parity bit or a checksum, the letters of the drawing don't know about it, and the host works it
out. `decode.py` does the same. It also works out the levels where the letters are the levels of a code and not the bits
themselves (`miller`, `pwm`, `qi`, `spdif` and `usb_signalling`).

Would sigrok notice a wrong level? `decode.py --flip --values 25` plays 25 values for each of the 41 with one letter
wrong, in every cell that has this letter (between 1 and 34 cells). In the four fixed messages one cell is wrong. Then
the decoder's words don't fit any more in 1,010 of 1,025 cases. The other 15 are changes that it can't show us:

* six are in the upper four bits of `caliper`, which the decoder drops;
* six are pulses in the two fixed infrared messages that got a little longer and are still within its tolerance;
* one is a seven with an extra segment, which it also reads as a seven;
* two are bits of `spdif` whose value it doesn't show or that the next subframe has too.

It reads the shipped programs as well. `decode.py --shipped` plays the recorded pins of 13 scenarios to it, and it finds
the bytes that the scenarios send in all 13: UART, I2C, SPI, SWD, CAN, PS/2, NEC, WS2812 and USB. JTAG isn't among them,
because our JTAG scenario only shifts words and never walks through the states that the decoder looks for.

sigrok's library is under the GPL and isn't in this repository. To run it again:

```
tools/draw/decode/library.sh /tmp/sigrok                       # fetches it at commit 71f4514 and builds it, needs gcc and the headers of glib and Python 3
python3 tools/draw/decode/decode.py /tmp/sigrok --jobs 4       # the 44, a minute or two
python3 tools/draw/decode/decode.py /tmp/sigrok --flip --values 25 --jobs 4     # one wrong letter in each value: 1010 of 1025 noticed
python3 tools/draw/decode/decode.py /tmp/sigrok --shipped
python3 tools/draw/decode/decode.py /tmp/sigrok rgb_led_ws281x --drawings tools/draw/decode/corrected
python3 tools/draw/decode/decode.py /tmp/sigrok --show can     # everything that a decoder says about one drawing
```
