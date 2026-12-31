# Play a recording

Already have a recording from a simulator or logic analyzer? Pick one signal in a VCD file. `replay.py` converts it into data for a six-instruction program that plays it back.

```
$ python3 tools/draw/replay/replay.py words capture.vcd --signal can --out words.json
```

`words.json` has the program for the [host driver](../../../host/corollary_host.py) and the words. The host switches the
machine on and sends one word every 352 clocks, and the signal is on GPIO 1, in steps of 440 ns. It doesn't have to be
exact about that: up to four words wait in the FIFO, and it's enough if that never runs dry. With two to eight signals
it's another program, with GPIO 0 to 7 and steps of 3.52 µs.

What can go wrong on the way? The edges of a recording aren't on our grid, so each one moves by up to half a step, and a
pulse that is shorter than a step can get lost. The script says how much of that has happened. From there on it's exact,
and that's a theorem: for every waveform on this grid, of any length, there are words with which the RTL pins
show it, level after level, from reset. It's `Player.every_waveform` in
[`lean/Wave/Player.lean`](../../../lean/Wave/Player.lean), and `Player.every_waveform_fed` is the same theorem for every
host that keeps up. [DRAWINGS.md](../../../docs/DRAWINGS.md#and-a-waveform-of-any-length) has the idea behind it.

`play` does what the theorem says in a simulator. It plays the host's SPI signals into the Verilog in `src/`, compares
the pins with the steps on every clock, and writes them to a VCD file that you can put next to the recording. There is a
small recording here to try it with, one CAN frame with identifier 0x123, the data C0 00 1F FF and 5 stuffed bits:

```
$ python3 tools/draw/replay/replay.py play tools/draw/replay/can_frame.vcd --out /tmp/pins.vcd
chip.can: 1,637 steps of 440 ns on GPIO 1, an edge moves by at most 200 ns, edges lost: 0
52 words, one every 352 clocks
on the pins of the Verilog: 0 of 18,304 clocks differ from these steps
```

It needs Icarus Verilog (`IVERILOG` says where, if it isn't in the path), and its test bench takes 2 million clocks,
which is 80 ms of recording.

## What we have played

| | on the pins of the simulated Verilog |
|---|---|
| 1,000 random words on GPIO 1 (`check --words 1000`), one every 352 clocks | 32,000 steps as in the theorem, no difference in 352,000 clocks |
| the same words from a host that queues some of them and then sends each at a random time between "there is room for it" and "the chip needs it" | the same |
| 1,000 random words on GPIO 0 to 7 (the same run), from both hosts | 4,000 steps as in the theorem, no difference in 2 x 352,000 clocks |
| 24 random words for each program (the same run), each of them at the last moment, and then each as soon as there is room | no difference |
| the same two with one word a clock later than that, or a clock earlier | the pins are wrong, so the theorem doesn't ask for more than it needs |
| 100 CAN frames with 534 stuffed bits (`can <library> --frames 100`) | no difference in 1,689,952 clocks, and sigrok's decoder reads all 100 as they were made |

The CAN frames are here because no drawing can have them: where a stuffed bit goes depends on the data. For a recording
that doesn't matter. `replay.py can` makes frames with random identifiers and data at 125 kbit/s, writes them to a VCD
file, and does the rest as for any other file. Then sigrok's decoder has to find the identifier, the data and the CRC of
each frame on the pins. (`<library>` is the folder of [`library.sh`](../SIGROK.md#what-sigrok-says).)

## What it can't do

* It only sends. If the other side of the bus should answer, or if somebody else can pull the line low, you need a
  program for the protocol. The [shipped CAN transmitter](../../../docs/PROTOCOLS.md) looks at the acknowledge of the
  receiver, for example, and here that bit is part of the recording.
* The host has to keep up. An SPI write takes 326 of the 352 clocks that a word lasts, so there isn't much time for
  anything else, and a host that has used up its four words catches up slowly. If a word is late, the last level stays
  until it comes. We have only done this in simulation.
* `z` in the file counts as high, because the chip doesn't let go of the pin here.

## The files

| file | |
|---|---|
| `replay.py` | the four commands: `words`, `play`, `check` and `can` |
| `can_frame.vcd` | the small recording, made with the functions of `replay.py` |
| `player.json` | the two programs, their register writes and the numbers of the theorems, written by Lean |
| `Player.lean` | writes that file from `lean/Wave/Player.lean` |
