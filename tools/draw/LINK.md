# One drawing, two chips

If I draw what goes over a wire, can I use that same drawing to program both ends? `draw link` searches for a sender and a receiver, then generates a theorem that the bits arrive under the stated timing assumptions.

In [Jane Street’s UART test](https://github.com/janestreet/hardcaml_hobby_boards_kernel/blob/501b826f953fa1c2db6447d23b48d3f6af3cf7c6/test/test_uart.ml), the transmitter sends 42 and then 43 straight to the receiver. Here’s the waveform from that test.

```
│txd      ││    ┌───┐       ┌───┐   ┌───┐   ┌───────────────┐   ┌───────┐   ┌───┐   ┌────│
│         ││────┘   └───────┘   └───┘   └───┘               └───┘       └───┘   └───┘    │
│         ││────────┬───────────────────────┬───┬───┬───────┬───────────────────────┬───┬│
│tx$sm_tx ││ Start  │Data                   │St.│Co.│Start  │Data                   │St.││
│         ││────────┴───────────────────────┴───┴───┴───────┴───────────────────────┴───┴│
```

Its first frame as a [drawing](hardcaml/wire/txrx_6n1.txt), with a letter for each bit of the data and 8 clocks for each
character (the sender's program makes the first one 9):

```
cell 8
out 1 txd -_abcdef--
```

`draw link` takes that, looks for a program for each end of the wire, and writes a theorem about the two of them:

```
$ cd lean && lake build draw Wave && lake exe draw link ../tools/draw/hardcaml/wire/txrx_6n1.txt -o /tmp
the sender                                   the listener
00 87a0              pull [7]                00 2081              wait 1 gpio 1
01 e000              set pins, 0             01 2001              wait 0 gpio 1
02 e645              set y, 5 [6]            02 e945              set y, 5 [9]
03 6601  loop3:      out pins, 1 [6]         03 4601  loop3:      in pins, 1 [6]
04 0083              jmp y-- loop3           04 0083              jmp y-- loop3
05 e001              set pins, 1

the first cell takes 9 clocks
one host sends      __________________________fedcba
the other one gets  fedcba__________________________
also for two clocks that differ by at most 5 %

$ lake env lean /tmp/txrx_6n1_link.lean
```

The tool prints the two programs one after the other. The `arrives` theorem starts both chips in reset, connects the pins as drawn and loads both programs over SPI. Start the listener first. The sender can start on the same clock or wait as long as you like.

By the end, the listener’s RX FIFO contains exactly the predicted words, including every bit the sender supplied. For this six-bit example the proof covers all 64 values and every nonnegative start delay.

It works for a clock and a data line too, or for a whole display bus. The only condition is that one chip acts on all
lines.

## With a clock for each chip

But two boards have two crystals, and in `arrives` both chips run on one clock. That's what the last line of the tool is
about. For this drawing it also writes a second theorem, `arrives_apart`, in which each chip has a clock of its own.

All that this theorem knows about the two clocks is how far they drift apart. In every stretch of the run in which the
listener does `j` clocks, the sender does between 95 % and 105 % of `j`. It can also be up to one clock less or more
than that, because nobody knows where the edges of the clocks are. So they can be two steady clocks of different speed,
or one of them can be fast at first and slow later. And still every bit arrives, for all 64 values.

There are two more conditions here, about the start. The listener has to be switched on at least one of its clocks
before the sender (`lead ≤ g` in `Piece.ArrivesApart`, and `lead` is 1 for all the drawings below). And when the sender
is switched on it hasn't come to its first edge yet.

Why is that so? The listener finds the frame by its first edge, and from then on it counts its own clocks. The later it
looks, the less it knows about where the sender is. What it still knows is a drawing again
([`Drawing.heardApart`](../../lean/Wave/Drift.lean)): one column for each clock of the listener, with a level if all the
columns in which the sender can be have the same one, and with anything if they don't. The program of the listener has
to pass the check of that drawing, and Lean evaluates it like every other. The tool looks for the largest difference
with which it does, in steps of 0.1 % and up to 10 %. A long frame leaves less room than a short one: 5.8 % for a UART
frame with five bits, and 0.5 % for the 24 bits of `ws2812`. (A crystal is usually off by 0.01 % or less, so that's
still plenty.)

That works for 11 of the 15 drawings below. `hc595`, `i2s` and `lcd_nibbles` have a clock on a wire of its own. Their
listeners wait for each of its edges, and here everything is counted from the first one, so for them we only have the
theorem with one clock. And `one_wire` is too long. The time and the memory for this check grow with the square of the
number of clocks, it has more than 12,000 of them, and Lean needs more than 48 GB for that. So the tool stops at 4,096.

### And in a simulator

[`simulate_link.py`](simulate_link.py) tries the same without Lean. It takes the two programs from the JSON file that
`draw link` writes too, and the simulator Icarus Verilog runs them on two copies of the Verilog, each with a clock of
its own. Both hosts load their programs over the SPI pins, the payload, the time in between and the phase of the clocks
are random, and at the end the listener's host reads its words back over SPI. With the clocks as far apart as the
theorem allows, slower, faster, and with a speed that jumps between the two on the way, no word was wrong in 11 x 60
rounds. Then it moves the clocks farther apart, until a word is wrong in one of 20 rounds:

![For 11 drawings a bar for the range of the theorem, and a mark on each side where the simulation has its first wrong word, always outside of the bar](../../docs/figures/two_clocks.svg)

| drawing | the theorem | first wrong word with a slower sender | with a faster one |
|---|---|---|---|
| [`dshot600`](pictures/dshot600.txt) | 1.1 % | 1.2 % | 1.2 % |
| [`lin_header`](pictures/lin_header.txt) | 1.1 % | 1.2 % | 1.6 % |
| [`manchester`](pictures/manchester.txt) | 1.3 % | 1.4 % | 2.8 % |
| [`uart_115200`](pictures/uart_115200.txt) | 5.2 % | 5.9 % | 5.9 % |
| [`uart_tx`](pictures/uart_tx.txt) | 4 % | 4.8 % | 6.1 % |
| [`ws2812`](pictures/ws2812.txt) | 0.5 % | 0.6 % | 0.8 % |
| [`tx_5n1`](hardcaml/wire/tx_5n1.txt) | 5.8 % | 7.2 % | 10.3 % |
| [`tx_6n2`](hardcaml/wire/tx_6n2.txt) | 5 % | 6 % | 7.9 % |
| [`tx_7e1`](hardcaml/wire/tx_7e1.txt) | 4 % | 4.5 % | 6 % |
| [`tx_9n1`](hardcaml/wire/tx_9n1.txt) | 4 % | 4.2 % | 5.5 % |
| [`txrx_6n1`](hardcaml/wire/txrx_6n1.txt) | 5 % | 6.3 % | 8.7 % |

(The theorem has a number for each side, and the tool looks for a range that is the same on both. On the side where a
word goes wrong first, that is 0.1 to 1.4 percentage points outside of the theorem, so on this side the theorem gives
very little away. On the other side it's 0.1 to 4.5 points: with `tx_5n1` the first wrong word came with a sender that
is 10.3 % faster, and the theorem goes up to 5.8 %. The theorem has to hold for every phase and for every way to drift,
and the simulator tries 20 of them with random words. So a mark in the picture is where we have seen a wrong word, and
there may be one before. The table is [`links_simulated.tsv`](links_simulated.tsv).)

## All that we tried

`judge.py --link` does this for a folder of drawings. It doesn't trust the tool. It writes a second Lean file, which
includes the drawing and states the theorem in its own words: every letter in the drawing is sent and arrives. Lean has
to accept that too. Below are the 17 [examples](pictures) and five drawings from [Jane Street's
tests](hardcaml/README.md). 15 of the 22 have a program for both ends and the theorem, 10 of the examples and all five
from Jane Street:

| drawing | bits | instructions of the sender | of the listener | how far the clocks may differ |
|---|---|---|---|---|
| [`dshot600`](pictures/dshot600.txt) | 16 | 6 | 6 | 1.1 % |
| [`hc595`](pictures/hc595.txt) (first column low) | 8 | 8 | 8 | one clock |
| [`i2s`](pictures/i2s.txt) (first column low) | 32 | 12 | 16 | one clock |
| [`lcd_nibbles`](pictures/lcd_nibbles.txt) (first column low) | 8 | 7 | 7 | one clock |
| [`lin_header`](pictures/lin_header.txt) | 8 | 13 | 7 | 1.1 % |
| [`manchester`](pictures/manchester.txt) | 8 | 10 | 5 | 1.3 % |
| [`one_wire`](pictures/one_wire.txt) | 8 | 8 | 11 | one clock |
| [`uart_115200`](pictures/uart_115200.txt) | 8 | 6 | 9 | 5.2 % |
| [`uart_tx`](pictures/uart_tx.txt) | 8 | 6 | 5 | 4 % |
| [`ws2812`](pictures/ws2812.txt) | 24 | 6 | 5 | 0.5 % |
| [`tx_5n1`](hardcaml/wire/tx_5n1.txt) | 5 | 6 | 5 | 5.8 % |
| [`tx_6n2`](hardcaml/wire/tx_6n2.txt) | 6 | 6 | 5 | 5 % |
| [`tx_7e1`](hardcaml/wire/tx_7e1.txt) | 8 | 6 | 5 | 4 % |
| [`tx_9n1`](hardcaml/wire/tx_9n1.txt) | 9 | 6 | 5 | 4 % |
| [`txrx_6n1`](hardcaml/wire/txrx_6n1.txt) | 6 | 6 | 5 | 5 % |

And the ones without:

* `any_waveform` has no other end: pin 8 is an output of every chip, so nobody can listen there. (Draw the line on pins
  0 to 7 for that.)
* `i2c_write`, `jtag_dr`, `spi_device`, `spi_mode0`, `ssi_encoder` and `uart_rx` have none either: the chip has to act
  on every line for that, and each of these has a line that the chip reads.

(From [`links.tsv`](links.tsv), which also has the seconds that Lean needed.) A drawing whose line is open in its first
column (`?`) says nothing about the level at which the wire rests, so the tool takes it as low there and writes that
drawing into a file of its own. That's so for `hc595`, `i2s` and `lcd_nibbles`, and their theorems are about the drawing
with this line low.

## What it doesn't say

* For `hc595`, `i2s`, `lcd_nibbles` and `one_wire` both chips run on the same clock. For the shipped UART there is one
  more theorem: its receiver takes bit times from 69/9 to 76/9 of its own clocks at divider 1 (`uart_rx_tolerates`).
* It's about time and not about voltages. The wires have no delay of their own, and if one changes just as the clock of
  the listener ticks, its input takes the old level or the new one in this theorem, and nothing in between. (For the
  real thing the chip has a synchronizer with two flip-flops.)
* It ends at the words in the listener's RX FIFO. That a host reads such a word over SPI is another theorem
  (`pins_read`), and not a part of this one. The simulator does it.
* It's one drawing from reset, not a stream of them.
* The wires have pull-ups, and until the sender is on they rest at the levels of the first column.
* Pins 8 to 14 are outputs on every chip, so nobody can listen there.

## To run it again

```
cd lean && lake build draw Wave
python3 ../tools/draw/judge.py ../tools/draw/pictures ../tools/draw/hardcaml/wire /tmp/links --link --jobs 2      # about six minutes of processor time, up to 5.6 GB for one Lean process; ends with an error because of the refusals
python3 ../tools/draw/simulate_link.py /tmp/links --out /tmp/links_simulated.tsv --jobs 2      # two clocks in Icarus 13, with the files that judge.py has written; half an hour of processor time
```
