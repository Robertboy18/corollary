# Draw a waveform, get a program and a theorem

Type one line per wire and let `draw` look for a program that produces the signal. Lean checks the result against your drawing. Here’s a UART example. For the reasoning behind it, see [DRAWINGS.md](../../docs/DRAWINGS.md).

```
$ cat pictures/uart_115200.txt
# 8N1 at 115200 baud with the 25 MHz clock of the chip: 217 clocks per bit
cell 217
out  1 tx --_abcdefgh---

$ cd lean && lake exe draw prove ../tools/draw/pictures/uart_115200.txt
```

The letters are the payload, the bits that the host chooses for each frame. `draw prove` looks for a program that does
what the picture shows, checks it for every payload and every input at once, and writes `uart_115200.lean`. That file
includes your picture file as it is (`source`), and its theorems are about what a parser in Lean, `Wave.read`, finds in
this text. The tool doesn't get to say what the picture is. The theorem `on_pins` starts from reset. The host loads the
program over the SPI pins, sends the words and switches the machine on. From that clock on the RTL pins show
the picture, whatever the payload is, whatever the inputs do where the picture leaves them free, and however long the
breaks last. Lean checks it:

```
$ lake env lean uart_115200.lean
```

The Lean file finds the picture by its path, so if you move one of the two, change the path in `source`.

## Any number of frames

That was one frame, and a host sends more than one. So the file can have a second theorem, `frames`. It's there if a
frame takes one word and the program waits for it at a `pull` (the instruction that takes the next word from the host)
that leaves the pins alone. The host sends any number of words, each with a payload in the form that `choice` has, at
any times once the machine is on. Each word gives the picture as long as the session lasts, the pins rest in between,
and the host reads the words that came in, in order. The theorem asks for three things: no word is lost, all inputs are
high until the machine is on, and in each frame they fit the picture until the program is back at its `pull`.

Can the next frame cut off the end of this one? A program is often back at its `pull` before the picture is over, and if
the next word is there already, the next frame begins then. What it can cut off are only clocks in which every output is
at rest, that is at its level of the first column or open in the picture. They stay as drawn until the first edge of the
next frame. `draw prove` says how many clocks of a picture are over at least before the next frame can move a pin, or
why there is no such theorem. For this UART these are 2,853 of the 3,039 clocks, so all that the next frame can cut is a
part of the last cell. A word takes 326 clocks over SPI, so a picture that is over by then, like 9 of the examples,
isn't cut at all.

Three details:

* The session may end when the program is back at its `pull`, and what comes after its end isn't in the theorem. For
  this UART that can be the last 621 of the 3,039 clocks of the last frame, in which the line is high.
* If words are in the FIFO already when the machine is switched on, the next frame begins as soon as the program is
  back. This theorem has no such session.
* If the picture has a break, each frame has it at its shortest in this theorem.

If the program waits for its wires and not for the host, `frames` is a theorem of another kind. The wires show the
picture any number of times, back to back, each time with another payload and with breaks of another
length, and the host writes and reads its words in between. The pins are as drawn each time, and the host reads the
words in order. The words that go out have to be there when their picture begins, and here too all inputs are high until
the machine is on.

## When there is no program

The planner is the part of the tool that looks for programs. If it doesn't find one and the chip only sends, the host
does the coding. Its words hold every level of the picture, payload bits and constants alike, and one instruction,
`out pins`, puts them on the pins at the right time. The theorem is the same. `draw prove` then says "it plays what the
host sends", and `draw play <picture>` asks for such a program directly. The TX FIFO holds four words, and a step of k
neighboring lines takes k bits of one of them, so there is room for 128 steps of one line or 12 of nine.

If that doesn't work either, `draw prove` says why, draws what its best try does instead, and names a payload for which
it goes wrong.

## The picture

One line per pin: what the chip does with it, the pin, a name, and one character per cell. `cell 217` says that a cell
lasts 217 clocks.

| Line | |
| --- | --- |
| `out 5 mosi ...` | the chip drives the pin (0 to 14) |
| `pull 2 sda ...` | open drain: the chip pulls the pin low and lets go for high (0 to 7) |
| `in 6 miso ...` | the level comes from outside (0 to 7 and 15 to 19) |

| Cell | On an output | On an input |
| --- | --- | --- |
| `-` `_` | high, low | high, low |
| `a` to `z`, `0` to `5` | bit 0 to 25, 26 to 31 of the payload | the same |
| `A` to `Z` | the inverse of bit 0 to 25 | the same |
| `.` | nobody drives the pin | high |
| `?` | not looked at | any level, a new one in every clock |
| `:` | not a cell: the column before it lasts any number of clocks longer | the same |

These lines are optional, and what they say is part of the theorem:

| Line | |
| --- | --- |
| `cell 217` | the clocks that a cell lasts; without it there are 4 |
| `lead 3` | the first cell lasts 3 clocks longer than the others |
| `send ________________________hgfedcba` | a word that the host sends for this picture, the most significant bit first; the first of these lines is the first word |
| `get hgfedcba________________________` | a word that the host finds in the RX FIFO when the picture is over |
| `picture NAME` | the next picture in a file with several (`draw hear`) |

Without `lead` the first cell lasts at least one clock longer, since no program can change a pin before that. The tool
tries one clock first and then a few larger numbers. Without `send` and `get` it looks for the places of the payload
bits itself. The host may then send only bits that the chip shows, and every bit that comes in has to be in a word for
the host. In both cases the theorem says what it is (`choice`).

An `out` and an `in` line may share a pin: the chip sends, lets go with `.`, and reads. Text after `#` is a comment.

`pictures/` has UART in both directions, SPI from both sides, I2C, JTAG, I2S, 1-Wire, WS2812, DShot, LIN, SSI, a
74HC595, an HD44780 display and Manchester. Most of them are at clock counts that are easy to read. `uart_115200` and
`one_wire` are at real speed. [`pictures/results.tsv`](pictures/results.tsv) has a row for each of the 17 with what
`judge.py` says about it. [`hardcaml/`](hardcaml/README.md) has 13 more, made from the waveforms in a test of Jane
Street's, and the script that turns the pictures of a Hardcaml expect test into lines like these. (Hardcaml is Jane
Street's language for hardware, and its tests print waveforms.) `expect.py` in the same folder plays all pictures of
such a test as they are, and compares the pins with the text in the test. [`wavedrom/`](wavedrom/README.md) does this
for diagrams in WaveDrom, a text format for timing diagrams, and says what became of 60 that we picked from other
people's repositories at random. [`replay/`](replay/README.md) is for a recording instead of a picture: it turns a VCD
file, the format of simulators and logic analyzers, into words for one program that plays every waveform. In
`any_waveform` every level of four pins over eight clocks is a letter of its own, so its theorem is about all
4,294,967,296 waveforms of that size.

## When does it look?

`draw eye <picture>` finds the program too, and then opens every input clock that the program doesn't look at. For the
UART receiver this leaves one clock in each data bit:

```
  in   2  rx     --:_???????????a???????b???????c???????d???????e???????f???????g???????h???????----------??
```

The file that it writes has the theorem for this picture. So it is a proof that nothing outside these clocks can disturb
the byte. For a bus that is read it gives the setup and hold time in clocks: how long a level has to be there before and
after it is looked at. The new picture isn't the one that you have drawn, so the tool writes it into a picture file of
its own, here `uart_rx_eye.txt`, and the theorem is about that file.

The clocks that are left are enough, and that is what is proved. The tool opens one clock after the other and keeps it
open if the check still passes, so it has also found that each clock that is left is needed, but this is no theorem.
Columns with a break stay as they are.

## The other end of the wires

`draw listen <picture>` turns every line into an input, with a break of any length in front, and finds a program for a
chip that only listens. So the picture of a sender also gives a receiver, and the picture of a bus gives a sniffer: for
`i2c_write` it reports the byte and the acknowledge bit of the device.

`draw link <picture>` is for a picture in which the chip acts on every line. It looks for a program for each end, and
the theorem `arrives` in the file it writes is about two copies of the Verilog that are joined by the wires of the
picture. The listener is switched on, and the sender in the same clock or any number of clocks later. (If the listener's
program needs more time than that at the start, the file says how much.) Then for every payload the listener's host
finds in its RX FIFO the bits that the sender's host has sent.

In `arrives` the two chips run on one clock. If the listener needs only the first edge to find its place, the tool also
says by how many percent two clocks may differ, and `arrives_apart` in the same file is about that. There the listener
has to be switched on at least one of its clocks before the sender in all our examples, and the sender before its first
edge. The clocks may not drift farther apart in any stretch of the run. [`simulate_link.py`](simulate_link.py) runs the
two programs of such a file in Icarus, on two copies of the Verilog with a clock each.

The same bit can land in different positions in the two host words. Compare `choice` with `received` to see where it went. Of [22 drawings we tried](LINK.md), 15 worked for both sender and receiver, and 11 of those also passed the two-clock proof.

If the picture leaves a line open in the first column (`?`), both commands take it as low there, and print the picture
with that. `draw listen` writes the picture for the listener to `<name>_heard.txt`, `draw link` writes a picture that it
has changed in this way to `<name>_link.txt`, and the theorem is about the file that was written.

## Programs that exist already

An image is the name of a shipped program, or a JSON file as `tools/pio2corollary.py` writes it from any `.pio` file.

`draw show <image>...` prints the picture of a program. The host sends one word, with a letter for each of its 32 bits,
and the inputs stay high. This is what `send_pixels`, a program that somebody put on GitHub for an RP2040, turns out to
do:

```
  out  8  pin8   ____555544443333222211110000zzzzyyyyxxxxwwwwvvvvuuuuttttssssrrrrqqqqppppoooonnnnmmmmllllkkkkjjjjiiiihhhhggggffffeeeeddddccccbbbbaaaa-____
  out  14 pin14  ______--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--_____
```

If a program never stops, the picture ends after 64 changes. If it looks at the payload, the picture ends before that.

`draw check <picture> <image>` checks a program against a picture and writes the same Lean file for it. The picture
needs lines `send` and `get` for the words of 32 characters that the host sends and gets, most significant bit first. If
the first cell is longer by another number of clocks than 1, it also needs a line like `lead 3`. `draw show` writes
these lines too, so its output can go straight into `draw check`.

`draw hear <pictures> <image>` takes a file with several pictures. A line `picture NAME` begins each of them, with its
own `send` and `get` lines, and what comes before the first one holds for all. The theorem in the file that it writes is
that the program follows every sequence of these pictures, back to back, each with another payload and with
breaks of another length. So the program may do something else in each picture, and what it does may depend on what it
hears. In `address/` is a device that answers when it is called by its address and is silent after every other byte.
`answer.pio` is the program, `address.txt` has the ten pictures, and `answer.json` comes from the first of these
commands:

```
$ tools/pio2corollary.py tools/draw/address/answer.pio --pin rx=2 --pin tx=1 --in-pins rx --set-pins tx 1 \
      --out-pins tx 1 --in-shift left manual 32 --out-shift right manual 32 \
      --init "set pins, 1" --init "set pindirs, 1" --init "set y, 18" -o tools/draw/address/answer.json
$ cd lean && mkdir -p ../../out
$ lake exe draw hear ../tools/draw/address/address.txt ../tools/draw/address/answer.json -o ../../out
$ lake env lean ../../out/address.lean
```

When a picture is over, the program has to be ready for each of the others, and the words of the picture have to be used
up. If it already asks for its next word before that, there is no such theorem, because what comes then depends on how
quick the host is.

## Without taking the tool's word for it

```
$ python3 ../tools/draw/judge.py ../tools/draw/pictures/uart_115200.txt ../../out      # in lean/, after lake build draw Wave
```

`judge.py` takes pictures or directories with pictures, runs `draw prove` on each and lets Lean check the file. Then it
writes a second Lean file, `uart_115200.says.lean`, that knows nothing of the tool. It includes your picture file and
says in its own words that there is a program for it (`Says ... x.OnPins ws`), and Lean has to accept the theorem of the
first file as the proof. So a tool that has read another file, lost a line or proved something else doesn't get through,
and neither does a file that declares an axiom. `results.tsv` has a line for each picture. `judge.py` ends with an error
if a picture has no program or no theorem, or if there are no pictures in a directory.

If it is the host that starts a frame, the last column of that table has two numbers for `frames`, here
`word 2853/3039`. The picture has 3,039 clocks, and at least the first 2,853 are over before the next frame can move a
pin. The second Lean file states both. The first number is a lower bound, so it doesn't say that a clock behind it is
ever cut. If it is the wires that start a frame, the column says `wires`.

With `--link` it does this for `draw link`. The second file says that there is a program for each end of the picture's
wires, that every letter in it is in a word that the sender's host sends, and that each of these bits arrives. Lean has
to accept that. The table is `links.tsv`. With a number in its column `clocks` the same is stated and accepted for two
chips with a clock each.

## The same in a simulator

`draw prove` also writes `<name>.json`: the program, the words and the picture, for a host. The theorems are about the
program in the Lean file, and nothing in Lean says that the one in this file is the same. What we have for this file is
a test: `simulate.py <directory>` reads only these files and knows nothing of Lean. It sends each program over the SPI
pins into the Verilog of `src/` and runs it in the simulator Icarus Verilog, with random payloads, random levels for
every `?` and random lengths for every break. It compares every pin in every clock with the picture, and reads the
received words back. Then it plays the picture once more with another payload and without a reset, which `on_pins`
doesn't cover, and counts the two separately.

`draw link` writes `<name>_link.json`, with the same for each of the two chips, under `sender` and `listener`, and under
`apart` how far their clocks may differ, in thousandths. `simulate_link.py <directory>` plays these
([LINK.md](LINK.md#and-in-a-simulator) has what came out). `host/corollary_host.py` takes a program from such a file
like any other: `corollary.load(0, json.load(open("txrx_6n1_link.json"))["sender"]["firmware"])`.

`draw hear` writes the same kind of file, with all its pictures in it. Then every round is a random sequence of 100 of
them, back to back, and the host writes the words that they need and reads the ones that they leave while
they are on the wires.

```
$ python3 ../tools/draw/simulate.py ../../out --rounds 20      # in lean/, needs iverilog
```

## What it can't do

* The length and the timing of the picture don't depend on the payload. So there is no bit stuffing (extra bits after a
  run of equal ones), no clock recovery and no parity bit that the chip computes.
* The theorem that the tool writes for one program is about one picture: `on_pins` from reset, and `frames` about the
  same picture any number of times. If there is no `frames` in the file, the program still starts again after the
  picture, but that the next frame is right too isn't part of the statement. Draw two frames to have it for two. A
  second frame can't be as drawn if the picture ends with other levels than it begins with. And if the host plays the
  picture, the last word is used up first, so the next frame begins later.
* 32 payload bits out and 32 in, one state machine, 32 instructions. Lines with payload bits lie next to each other, and
  so do the control lines of a group, at most four. There is one such group by side-set, and one more if the data lines
  are never at a constant level. If there are more than ten pins from the first output to the last, it depends on the
  first levels of the ones in the middle.
* The host can play a picture only if the program doesn't have to look at an input for it: no breaks and no payload on
  an `in` line. All lines are of one kind, and an `out` line isn't let go.
* A line with a break needs a known level there. A picture with breaks runs at divider 1.
* Inputs that have no line in the picture are high. Draw a line of `?` for one that isn't. And until the machine is on,
  all inputs are high.
* Levels are whole clocks, after the two flip-flops of the input synchronizer. Nanoseconds and metastability (a
  flip-flop that hasn't decided yet) are outside.

## What it costs

Most of the pictures here take Lean about ten seconds of processor time. The cost grows with the number of clocks in
which the machine does something, with the number of different columns, and with the number of free bits. Take a 32-bit
payload on a data line, with a clock line beside it and one clock per cell. Then 326 clocks take 14 seconds of processor
time and 2.0 GB, and 1,318 clocks take 40 seconds and 3.1 GB. The picture of a program from GitHub with 4,000 clocks in
2,000 columns takes 60 seconds and 4 GB. Clocks in which only the divider counts are cheap.

These numbers are for `on_pins` alone. With `frames` in the file it is about twice the time, 25 and 76 seconds, and a
bit more memory, 2.2 and 3.5 GB. If one picture is enough for you, delete `again` and `frames` from the file, and their
names in its last line. The ten pictures in `address/` take 40 seconds and 2.9 GB.

The file also has the cells of the picture one by one (`page`), and `reads` proves that this is what `Wave.read` finds
in your text. That part is cheap: Lean's kernel reads 430 characters in 0.6 seconds, 2,272 in 2.7 and 4,749 in 5.6. The
second file of `judge.py` takes two seconds more, whatever the picture is.

Nothing that long is part of a build. `lake build Wave draw` checks the drawings in `lean/Wave/` and builds the tool,
which takes about nine minutes of processor time, and CI, which GitHub runs on every push, checks three small pictures
on top. For a long picture the tool still finds the program in seconds, and only Lean is expensive, so whoever wants the
theorem runs it by hand: one file at a time, with a limit on the memory. What is still expensive is a long picture with
thousands of free input bits, because Lean then works with as many runs at once.

```
$ systemd-run --user --scope -p MemoryMax=48G -p MemorySwapMax=0 lake env lean long_picture.lean
```

## What has to be trusted

Your picture, and the definitions that say what it means:

* `Wave.read` and `Page.allows` in `lean/Wave/Page.lean` (the parser, about 100 lines), `Drawing.ofChars` in
  `lean/Wave/Text.lean`, `Drawing.Shows` and `Drawing.Fits` in `lean/Wave/Drawing.lean` (about 60 lines), and
  `Piece.OnPins` in `lean/Wave/Meets.lean`;
* for `frames` also `Piece.Repeats` there with `Drawing.Repeats` in `lean/Wave/Stream.lean`, or `Hears` in
  `lean/Wave/Listen.lean`, whichever the file has;
* for `link` it's `Piece.Arrives` in `lean/Wave/Meets.lean` with `Drawing.joined`, the wires, in `lean/Wave/Link.lean`,
  and for two clocks `Piece.ArrivesApart` in `lean/Wave/Clocks.lean` with `Drift` in `lean/Wave/Drift.lean`.

The planner and this tool don't have to be trusted: Lean checks the program that they propose, and it reads the picture
itself. If you load the program from `<name>.json`, you do trust the tool to have written the same program there as in
the Lean file.

The axiom check at the end of a file is part of that file, so if you didn't write the file yourself, let `judge.py` look
at it. It is made to find mistakes and not to stop somebody who wants to deceive you: a Lean file can also change what
the words of a file that imports it mean, with a macro for example.

For the step from the netlists in Lean to the Verilog, and for Lean itself, see
[`docs/VERIFICATION.md`](../../docs/VERIFICATION.md).
