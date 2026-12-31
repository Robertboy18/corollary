# Draw a waveform, get a theorem

When I look at a protocol datasheet, the timing diagram is usually the first thing I want to see. What if that diagram was enough to write the program? Here you type the signal as text, a tool finds a program, and Lean checks it against the drawing for every payload under the stated assumptions.

Here’s the whole spec for one UART example.

```
# 8N1, 8 clocks per bit, least significant bit first
cell 8
out 1 tx   --_abcdefgh---
```

Each character is one cell. A dash means high, an underscore means low, and `a` through `h` stand for the bits of any byte. `lake exe draw prove` finds a program and embeds this exact text in a Lean file. Lean parses the text itself.

Starting from reset, the host loads the program over SPI, sends a word and starts the machine. The theorem says the output matches the drawing through the last cell for all 256 bytes. The proof uses the netlists Yosys reads from `src/`. See [VERIFICATION.md](VERIFICATION.md) for what that assumes.

Clocks are counted from the one in which the machine is switched on, and the first cell is a bit longer than the others:
a program needs at least one clock before it can change a pin. Here it is one, so the start bit begins in clock 17 and
not in clock 16, bit `a` in clock 25, and the drawing is over after 113 clocks. The theorem says how many extra clocks
there are, and a line `lead N` in the drawing asks for exactly `N`. Everything after the first cell is as long as it is
drawn.

Hardcaml, Jane Street's hardware library, has a nice habit: a test prints the waveform as text, and the text is kept in
the source as what one expects. This is the same habit, except that the letters in the picture stand for every value at
once, and that Lean checks it instead of a simulator.

The format and the commands are in [`tools/draw/README.md`](../tools/draw/README.md). Here we explain why it works, and
how far it goes. The programs that come with the chip are in [PROTOCOLS.md](PROTOCOLS.md).

## The short version

If a protocol has no program yet, draw its waveform. This is the header of a frame on the car bus LIN, on GPIO 1. Each
character lasts 8 clocks and the first one 9. `-` is high, `_` is low, and a letter is a bit that the host chooses:

```
cell 8
out 1 lin --_____________-_-_-_-_-_-_abcdefgh----
```

It's the drawing in the film at the top of the [README](../README.md).

`lake exe draw prove` looks for a program that does this, and writes a theorem about your file, in which Lean itself
reads the drawing. The theorem starts at reset, goes through the SPI pins and holds for every value of the letters, with
the chip's other inputs high.

![A drawing of a LIN header, the program of 13 instructions that the planner found for it, and what the theorem says](figures/drawing.svg)

How far does this go? 67 of the decoders of sigrok, open source software for logic analyzers, read protocols from the
wires, and six of these only measure something. For each of the other 61 an AI agent that couldn't run the tool drew one
unit, such as a frame or a command. 29 of these 61 drawings got a program and a theorem [in the first
run](#does-it-only-work-for-protocols-that-we-had-in-mind), 31 were refused, and for one there is a program but no
answer from Lean. Then we taught the tool three more things, and now it's 44, 16 and one. In eight of the new ones the
host works out every level and the program only plays them. [SIGROK.md](../tools/draw/SIGROK.md) has the story, and
[sigrok.tsv](../tools/draw/sigrok.tsv) every outcome, refusals included.

I haven’t checked each drawing against its protocol standard. As a sanity check, sigrok’s decoders recovered the expected values from [41 of the 44 drawings with proofs](../tools/draw/SIGROK.md#what-sigrok-says).

We also had a generator make up 100 protocols from a public random number, and all 100 got a program and a theorem. That
wasn't a blind test, though: the generator and the tool come from the same hands, and we had improved the tool on 620
others before.

The timing of a drawing can't depend on the data, so bit stuffing (extra bits after a run of equal ones) and clock
recovery (finding the sender's clock in the data) are out. (To send stuffed bits, let the host work out the levels and
[play them](#and-a-waveform-of-any-length).)

## What else is it good for?

A drawing has two ends, so it can be enough for two chips. For 15 of the 22 drawings that we tried it is, and this one
comes from a test of Jane Street's:

![A picture from a test of Jane Street's UART, its first frame as a drawing, a program for the chip that sends it and one for the chip that listens, and the theorem that every bit arrives](figures/two_chips.svg)

* **Every waveform.** If the host works out the levels, a program of six instructions is enough for all of them. For
  every waveform on a pin, of any length, in steps of 11 clocks (440 ns at 25 MHz), there are words with which the chip
  plays it, and [that's a theorem](#and-a-waveform-of-any-length). The host only has to keep the chip's FIFO, its queue
  of words, from running dry and from overflowing. Eight pins at once work too, in steps of 88. So the chip can play
  what a logic analyzer has recorded: [`replay.py`](../tools/draw/replay/README.md) makes the words from a VCD file, the
  usual format for recorded waveforms. We tried a file with 100 random CAN frames, and sigrok reads all of them from the
  pins of the simulated Verilog.
* **Two chips, one drawing.** `draw link` writes both programs and one theorem about the pair. It does that for [15 of
  the 22 drawings](../tools/draw/LINK.md) that we gave it: 10 of our 17 examples (three of them with a line low that the
  drawing leaves open at the start) and all five from Jane Street's test. For 11 of the 15 the chips can even have [a
  clock each](../tools/draw/LINK.md#with-a-clock-for-each-chip). For the picture above every bit arrives as long as the
  two clocks differ by at most 5 %, and for the LIN header of the film by at most 1.1 %. (The 11 go from 0.5 % to 5.8 %.
  The listener has to be switched on at least one of its clocks before the sender, and the sender before its first edge.
  In a simulation with two clocks the picture above has its first wrong word when the sender is 6.3 % slower or 8.7 %
  faster.)
* **Jane Street's pictures.** Hardcaml prints waveforms as text, and its tests keep them. We found 350 of these
  pictures, in 14 of the 28 public repositories of Jane Street's with Hardcaml in their name, and the chip can play the
  signals of one bit in 255 of them, 750 in all. (It leaves out the clocks and the buses.) We did that in simulation and
  printed the pins as Hardcaml does, and [these 750 are the same
  text](../tools/draw/hardcaml/README.md#all-their-public-pictures). Seven of the pictures, from the test of a UART,
  also became 13 drawings, and [all 13 have a program of their own and a theorem](../tools/draw/hardcaml/README.md). Try
  it with an expect test of yours, a test that keeps its own output in the source.
* **Other people's diagrams.** `wavedrom.py` does the same for diagrams in WaveDrom, the usual text format for timing
  diagrams. We took [60 from as many GitHub repositories](../tools/draw/wavedrom/README.md) at random. 12 are too big:
  five have more lines than the 15 pins that the chip can drive, and seven need more than the one word of 32 bits that
  our planner sends. 24 of the other 48 got a program and a theorem, 18 of them by rules from before the first run and
  six by rules that we added later.
* **Is the drawing right?** Lean checks that the pins carry the drawing, and not that the drawing is the protocol. For
  that we asked sigrok. 44 of the 61 protocols that it reads from the wires have a drawing with a theorem, and [its
  decoders read 41 of these 44](../tools/draw/SIGROK.md#what-sigrok-says): for 100 random values of the letters they
  print what we expect, in the right order. (29 of the 41 were played as drawn. For the others we put something around
  the drawing, repeated it or left out some values.)
* **For debugging and reverse engineering.** `draw listen` turns the picture of a sender into a program that only
  listens, so [the picture of a bus gives a sniffer for it](../tools/draw/README.md#the-other-end-of-the-wires). Two of
  the [shipped programs](PROTOCOLS.md) are for this too: `edges` measures how long each level of an unknown signal
  lasts, and `i2c_sniff` reports what happens on an I2C bus that it doesn't drive.

There is no silicon yet, and the chip has only run in simulation. [Three things to know](README.md#three-things-to-know)
has that and the other limits.

## Who reads the drawing?

We say that the tool doesn't have to be trusted. But what if it misreads the drawing? If it lost a line, or mixed up two
pins, it would find a program for the wrong picture, and Lean would happily prove that this program shows the wrong
picture.

So Lean reads the drawing itself. The Lean file has your text file in it with `include_str`. A small parser, `Wave.read`
in `lean/Wave/Page.lean`, takes the text apart. And `Says` is the form of every theorem about it: this holds for the
pictures that `read` finds in this text. The tool only proposes what it takes the picture for, and if that isn't what is
in the file, there is no proof. A line that is too short, an unknown character or a pin that doesn't exist are errors
for `read`, and about a file with an error there is no theorem at all.

By default the tool can choose how many extra clocks to put in the first cell and where the payload bits go in the host words. The theorem records those choices in `choice`. Use `lead`, `send` and `get` to specify them yourself.

Even with the defaults, `Page.allows` only lets the host send payload bits the chip will output. Every incoming bit must reach the host. Otherwise you could “prove” the receiver worked by giving it the answer up front.

One question is left: is it really your file that the Lean file includes? It's the tool that wrote down which file that
is, and [`judge.py`](../tools/draw/README.md#without-taking-the-tools-word-for-it) doesn't take its word for it. It
writes a second Lean file, which includes your drawing and states the theorem once more, and Lean has to accept that
with the proof from the first. So nobody has to trust the tool that looked for the program, not even to have read the
drawing correctly. (That's about mistakes. It can't stop somebody who writes a Lean file to deceive you.)

All of this is about the program in the Lean file. The tool writes it into a JSON file for the driver as well, and no
theorem says that the same program is in there.

## How can nine runs cover 256 bytes?

Take two payload bits instead of eight, and write down what the pin does for the payloads 00, 01 and 10, one column per
bit time:

| payload `b a` | idle | start | `a` | `b` | stop |
| --- | --- | --- | --- | --- | --- |
| 00 | 1 | 0 | 0 | 0 | 1 |
| 01 | 1 | 0 | 1 | 0 | 1 |
| 10 | 1 | 0 | 0 | 1 | 1 |
| XOR of the three | 1 | 0 | 1 | 1 | 1 |

The last row is exactly what the pin does for 11, and nobody ran 11.

This isn't luck. Shifting, writing a pin, reading a pin, inverting and the CRC are all linear over GF(2), up to a
constant. (GF(2) is the arithmetic of single bits, in which adding is XOR.) The constant survives as long as we add an
*odd* number of runs. So a program that takes the same path for every payload can be run on "nothing set" and on "only
bit `i` set" for each `i`. The XOR of the right runs is then the run for any payload we like. For n bits that is n + 1
runs instead of 2^n. For the 32-bit word of the UART it is 33 runs for 4,294,967,296 words.

And if the program does look at the payload, say with a `jmp !x`? Before every such step the evaluation asks whether the
answer is the same for every payload, and if it can't tell, the check fails. It can tell if X is zero in all the runs,
or if some bit of X is one in all of them, because then an odd number of runs has a one there too. So there is no side
condition to remember. (The shipped WS2812 program fails this check, because its jumps depend on the data. It has its
own proof.)

In Lean, all the runs sit next to each other in one natural number, 64 bits for each, and the kernel, the part of Lean
that checks proofs, does the XORs with its big number arithmetic. The theorem for one execution cycle of a machine is
`tick_mix` in `lean/Wave/Mix.lean`, for every program, configuration and state.

## What about the inputs?

An input that may do anything is just more unknown bits. In a drawing that is a `?`:

```
in 2 rx   -:_???????????a???????b???????c???????d???????e???????f???????g???????h???????----------
```

This is the shipped UART receiver, one clock per cell. It needs the first clock of the start bit, one clock in each data
bit, and a line that is high again from the middle of the stop bit on. Each `?` is a level of its own, so in the other
67 clocks of the frame the line may be as ugly as it likes, and the byte still arrives. That is one evaluation with 76
runs, for 2^75 waveforms (`uart_rx_drawn`). It is an eye diagram (many bits of a line drawn on top of each other, which
shows when its level has settled), except that nobody had to measure anything.

A nice consequence is the tolerance. A sender whose bit time is wrong by up to 5.5 % in either direction still has the
right level in those clocks. So every such sender is understood (`uart_rx_tolerates`), at any bit rate in that range and
not only at the ones somebody tried. In numbers: a bit should last 8 clocks, and it may last more than 68/9 and up to
76/9 of them. (As a bit rate that is from 5.2 % too slow to 5.8 % too fast.) That is for a start bit that begins right
at a clock. If it begins anywhere between two clocks, the same theorem allows 69/9 to 76/9 clocks, so a bit that is
4.1 % too short or 5.5 % too long. All of this counts what the chip sees behind its synchronizer. How steep an edge is
or how much it jitters isn't in there.

`draw eye` does this for a new drawing: it finds the program and then opens every input clock that the program doesn't
look at. For the SPI controller among the examples it shows that MISO counts in 8 of the 48 clocks: in the last one
before SCK falls, except for the last bit, which is read right before SCK rises. So the setup and hold times (how long
before and after a clock edge the data has to be stable) come out as a theorem as well, in whole clocks and as the chip
sees the pin behind its synchronizer. What the theorem says is that a right level in these clocks is enough. The tool
opens one clock after the other as long as the check still passes, so it has also tried that none of the 8 can go, but
that isn't part of the theorem. It leaves a column with a break as it is. And these are digital setup and hold times:
what the flip-flop needs around the clock edge, in nanoseconds, is another matter.

## And waiting?

The `:` in the drawing is the break mark from a datasheet: the column before it lasts any number of clocks longer. If a
program waits there, one more clock leads back to the same state, and then so do a million. The check follows all states
that a longer break can lead to until no new one comes, and goes on from each of them (`runMarked_stretch`). A device
that listens to somebody else's clock has a break in every half period, and then the theorem holds for every clock,
however slow or irregular, as long as each half is at least as long as drawn.

## And the next frame?

So far a drawing is one frame from reset, and a UART that sends one byte and then falls silent isn't terribly useful.
After the frame the program is back at its `pull` and waits for the next word. But the chip isn't quite as it was: a
counter has run out, or MOSI still has the last bit. So the next frame starts in another state, and the evaluation of
the first one says nothing about it.

The way out is to treat those bits like a payload as well. `Drawing.again` is one more evaluation of the same drawing.
It starts from every state in which the program may wait at its `pull`, with any levels in the synchronizer, and checks
that the frame is as drawn and that it ends in such a state again. Then the next frame can follow, and the one after
that. The rest is a proof by induction, once for all programs, and one evaluation is enough for any number of frames
(`Drawing.frames_on_pins`):

From reset, the host loads the program and switches the machine on. Then it writes words, reads what has come in and
rests, in any order and as often and as long as it likes. Every word gives a frame, from the clock on in which the
program looks for a word and finds it, and the frame is as drawn until the next one begins or the session ends. In
between the pins rest at the levels of the first column, and the inputs may do what they like. And what the host sees on
MISO in its reads are the words of the frames, in order. There are five conditions:

* Each word is a payload in the form that the file gives for it (`choice`), for the UART from the top the byte in the
  low eight bits and zeros above.
* All input pins are high until the machine is on.
* In each frame the inputs are as drawn until the program is back at its `pull`.
* The session lasts until the program is back there after the last word.
* At the end the debug flags of the machine, which the host can read, say that no word was lost.

Is it the whole drawing each time? Not always. Two things can cut the end off, and one should know what they cut.

The first is the end of the session. The theorem is about the clocks of the session and no others, and a session may end
as soon as the program is back at its `pull`. Take the UART from the top. The stop bit begins in clock 89, and in the
same clock the program is back at its `pull`. If the session ends there, the theorem has the first 89 clocks of the last
frame, and it says nothing about the other 24, in which the line is high. If the host goes on for 24 clocks more, all
113 are in it.

The second is the next frame. If its word is waiting when the program is back, it begins at once. But the host sends all
its words once the machine is on, and one takes 326 clocks over SPI. So the next frame of this UART begins 326 clocks
after the last one at the earliest, and by then the 113 clocks are long over. It takes a longer frame. At 115,200 baud
the same UART (`uart_115200`) has 3,039 clocks, and the program is back at its `pull` after 2,418, soon after the stop
bit has begun. If the next byte is waiting there, the next frame begins at once, although the drawing has another 621
clocks of a high line. That doesn't hurt at first, because the next frame begins with a high line too, for 435 clocks.
So at least 2,853 of the 3,039 clocks are as drawn, even if the host sends one byte right after the other, and then
comes the next start bit.

A host can also put up to four words into the FIFO before it switches the machine on. This theorem has no such session.
There the next frame begins as soon as the program is back, so more can be cut off. With two bytes in the FIFO of the
small UART the second start bit comes in clock 106, and the last 7 of the 113 clocks are gone.

The theorem has this for every drawing. As long as the session lasts, a frame is as drawn until the next one begins, and
if every output is at rest in what is left of the drawing, until the first edge of the next one. (At rest means that it
is at the constant level that it has in the first column, or that the drawing leaves it open.) The files that the tool
writes say how many clocks that are at least. They also say that the next frame never cuts anything but clocks at rest:
a cell in which an output has another level is over before the next frame moves a pin (`Piece.Repeats`). If the next
frame could cut off such a cell in one of these sessions, there is no theorem about many frames for the program. A host
that waits until the drawing is over gets all of it. And often the next frame cuts nothing at all. With 12 of the
examples and 72 of the 100 protocols below the drawing is over before the next frame moves a pin, even if the host sends
one word right after the other. Besides `uart_115200` it can cut only `ws2812` among the examples and one of the 100
protocols, with at least 593 of 601 and 337 of 361 clocks as drawn. With the protocols from sigrok's list (see below),
which are drawn at real bit times, it is more common: 27 of these drawings have the theorem, and with 16 of them the
next frame can cut off clocks at the end. A protocol may need these clocks, like the end of frame and the intermission
of CAN, and then the host has to wait until the drawing is over. And if there has to be a pause between two frames, draw
it at the beginning. What comes before the first edge is never cut.

If the drawing has a break, this theorem is about frames in which it is as short as it can be. The theorem about one
frame has breaks of any length, and so has the one in the next section.

`draw prove` writes this theorem into the same file whenever it holds. It does for 14 of the 17 examples (two of the
others wait for their wires, see below, and `any_waveform` doesn't end as it begins) and for 73 of the 100 protocols
that nobody has in mind (see below). `lean/Wave/TwoBytes.lean` is an example in which every premise is met: two bytes of
a UART, back to back.

It needs a frame that takes one word, and a program that waits for it at a `pull` that changes no pin. The planner
writes such programs. The shipped `uart_tx` raises its pin in that instruction, so it keeps its own proof
(`uart_tx_stream`), and so do the programs that take their words with autopull, without an instruction for it.

## What if somebody else decides when?

In all of this the host starts a frame. But a receiver waits for its wire, and a device on somebody else's clock has to
answer when it is asked. For these there is a second theorem, `hears_on_pins`. It takes a list of drawings, each with
the words that the program needs for it and those that it brings in, and one evaluation for each of them. Then these
drawings may come in any order and as often as they like, back to back, each time with another payload and
with breaks of another length. Meanwhile the host writes words, reads words and rests. What goes out is as drawn, and
what the host reads are the words, in order. There are three conditions: all input pins are high until the machine is
on, the words for a drawing are there when it begins, and the debug flags say at the end that nothing was lost.

There is nothing cut off here: the session lasts exactly as long as the drawings on the wires together, so each drawing
is there in full, and the next one begins when it is over.

The shipped UART receiver is the first instance (`uart_rx_stream`). It has two drawings, the idle line and one byte. So
it gets any number of bytes right, at the full rate or with pauses of any length, and in 67 of the 80 clocks of a byte
the line may do what it likes. In `TwoBytes.lean` two bytes arrive with the wrong level in every clock of a data bit
before the one that counts, and the host reads them anyway.

`draw prove` tries this one if the other theorem doesn't hold, with a list of one: the picture itself, any number of
times. Among the examples it gives us `uart_rx` and `spi_device`, and among the 100 protocols 12 more. So 85 of them
have a theorem about any number of frames, 73 of the first kind and 12 of this one. In 14 of the others a device sends
on somebody else's clock and asks for its next word before the picture is over. What it does then depends on whether the
host has been quick, and a drawing can't say that.

## Only if the address matches?

A drawing has one shape for every payload, so a device that answers when it is called, and only then, isn't a drawing.
But it is a list of them. The call with the answer behind it is one, and the bytes for everybody else are eight more:
one for each bit in which such a byte can differ from the address first. The bits before that one are those of the
address, and the ones after it are open. Together they have all 256 bytes (`every_byte`).

`lean/Wave/Address.lean` has such a device in 14 instructions. It listens on a serial line, answers the byte `0x48` with
the next byte of its host, and says nothing after the other 255. The theorem (`only_when_called`) is about every
sequence of bytes on the line, back to back or with pauses of any length, as long as the host has the next answer ready
when a call begins. There is no planner behind this one, we wrote the program by hand.

That last condition is a real one. A call with its answer takes 162 clocks, and our host needs 326 clocks to write a
word over SPI. Four answers fit into the FIFO beforehand. So with one call right after the other the host falls behind:
the seventh call begins in clock 972, and by then there are only six words. The seventh comes in clock 978. Six calls in
a row are fine, and any number of them if enough other bytes or pauses come in between. While the device answers it
doesn't listen. The line may do what it likes then, and a byte that comes in the middle of an answer is lost. After
every other byte, "says nothing" means that TX stays high. The byte `0x58` and then a call with its answer are worked
out as an example, with every premise met (`answers`).

For your own program it works the same way. Write it for pioasm, draw what can happen on the wires, all in one file, and
`draw hear` writes the theorem that the program follows every sequence of these pictures. In `tools/draw/address/` is
the same device once more, as a `.pio` file with ten pictures. We also played them in Icarus, 100 random sequences of
100 pictures, with noise wherever a picture leaves the level open: 3,086 calls, 6,099 other bytes, 993,932 levels of TX
compared, and no difference (`tools/draw/simulate.py`). With another address in Y the same comparison fails right away.

It rests on a small observation about `jmp x!=y`. The runs may have different words in X, as long as there is one bit in
which X and Y differ in all of them. An odd number of ones adds up to one modulo 2, so X and Y differ in that bit for
every payload.

## And who is at the other end?

Another Corollary, for instance. If we turn every `out` into `in` and put a break in front, because a listener doesn't
know when it starts, then the same drawing describes the receiver. So the tool can look for that program too, and there
is a theorem that joins the two (`Drawing.arrives`). Take two copies of the Verilog and connect their pins with the
wires of the drawing. Let one host load the first program and the other host the second one. Switch them on, the
listener first or both in the same clock. Then for every payload, and however much later the sender starts, every bit
that the one host sends is in what the other host finds in its RX FIFO. The wires have pull-ups, and until the sender is
on they have to rest at the levels of the first column.

The two words need not look the same, and the theorem says where each bit is. For the UART the first host puts the byte
into the low end of its word, and the other one finds it at the high end, because the receiver shifts it in from the
left: `0x00000001` goes out and `0x01000000` comes in.

`draw link` writes both programs and this theorem for a drawing. So all that one has to write down for a link between
two chips is `--_abcdefgh---`. It works for ten of the 17 examples. Six of the others have an input already, and
`any_waveform` uses pins that are outputs on every chip. (It also works for the five pictures from a test of Jane
Street's UART that we gave it, which makes 15 of 22, and [`tools/draw/LINK.md`](../tools/draw/LINK.md) has all of them
in one table.) Three of the ten, `hc595`, `i2s` and `lcd_nibbles`, don't say at which level a line begins. A wire has
one, so there the tool draws this line low at the start, and the theorem is about that drawing. Both chips run on the
same clock in this theorem.

When the clocks differ a bit, there is another one, `Drawing.arrives_apart`. The listener finds the frame by its first
edge and counts its own clocks from there, so it knows less and less about where the sender is. What it still knows is a
drawing too, with `?` wherever the sender may be in one column or in the next one, and if the listener passes the check
of that drawing, every bit arrives. Nothing is assumed about the two clocks but how far they drift apart in any stretch
of the run, so the ratio may change on the way. (The listener has to be switched on at least one clock before the
sender, and when the sender is switched on it hasn't come to its first edge yet.) `draw link` looks for the largest
difference with which this works, and for 11 of the 15 drawings there is one: 4 to 5.8 % for the UART, 1.1 to 1.3 % for
LIN, Manchester and DShot, and 0.5 % for WS2812. Three of the others have a clock line. A listener finds its place anew
with every edge of it, and this theorem counts from the first edge only. The fourth is `one_wire`, which is too long for
this check.

## Does it only work for protocols that we had in mind?

That is the question, of course. We tried three things.

First, there's a generator of protocols that nobody has in mind (`tools/draw/trial.py`): random line codes with random
start and stop marks, clocked links in both directions and both roles, half-duplex lines, open drain slots, small
parallel buses. A public random number made up 100 of them, the tool wrote the programs, and Lean checked the theorems.
All 100 passed. Before anyone gets the wrong idea: this was a rehearsal. The generator and the planner come from the
same hands, the planner had been improved on 620 protocols from other numbers before, and the terms were written down
but not published before the round. The real draw needs published terms and is still to be done. The rules and the
outcome are in [`tools/draw/TRIAL.md`](../tools/draw/TRIAL.md) and [`REHEARSAL.md`](../tools/draw/REHEARSAL.md).

Second, sigrok has decoders for 67 protocols that read wires directly. Six of them only measure something. For each of
the other 61, somebody who had never seen the planner drew one complete unit at real bit times (three fresh agent
sessions did that, from the decoders and what they know of the standards). Then there was one run of the tool. 29 of the
61 got a program and a theorem, for example I2C, SPI, MDIO, DALI, 1-Wire, PS/2 and S/PDIF. 31 were refused, and one has
a program, but Lean ran out of memory. Oof. Many of the refusals were about the planner and not about the chip, though.
So we taught it three more things, and now it is 44 of 61. The second number is of course not blind any more.
[`tools/draw/SIGROK.md`](../tools/draw/SIGROK.md) has both rounds, with a reason for everything that is still refused.

What do 29 and 44 count? Drawings that have a proof, and not standards. Nobody has compared the 61 drawings with the
standards yet, they are what three agent sessions made of the decoders. (sigrok can read them, though. In 41 of the 44
that have a theorem its decoders find the values that we expect, 29 times as drawn. 12 times we put something around the
drawing, repeated it or left out some values. [`tools/draw/SIGROK.md`](../tools/draw/SIGROK.md) says what is wrong with
the other three.) And a drawing is one unit, not a protocol: the one for CAN is one frame with a fixed message, and its
theorem is about that message.

Third, there are pictures that people drew for themselves. WaveDrom is the usual format for them, and
`tools/draw/wavedrom/wavedrom.py` reads it. We took 60 diagrams from 60 repositories on GitHub at random. 12 of them are
too big: seven need more than the 32 bits that the planner can have the host send, and five have more than the 15 lines
that the chip has pins for. Of the other 48, 18 got a program and a theorem by the rules that we had written down
before. Then we taught the script two more ways to put the lines of a diagram on the pins, and now it is 24. The chip
plays every line of a diagram here (a bus that is drawn as one line is one wire), and many of them show a bus inside a
chip, so this is about pictures and not about protocols.
[`tools/draw/wavedrom/README.md`](../tools/draw/wavedrom/README.md) has the rules and all 60.

## What if the planner finds no program?

If the chip only sends, there is often a way out. The host works out every level and sends them all, and one
instruction, `out pins`, puts them on the pins at the right time. `draw prove` does this when the planner gives up, as
long as the levels fit into the FIFO, which has room for 128 of them.

The example `any_waveform` takes this to its end. It has four pins over eight clocks, and each of the 32 levels is a
letter of its own. So one evaluation with 33 runs proves that the chip can show every one of the 4,294,967,296 waveforms
of that size. (`draw play` does it with that one instruction. The planner finds a program with nine.)

## And a waveform of any length?

128 levels are over quickly. Can the host go on? `Drawing.again` from above evaluates a frame that begins in the state
in which the last one has ended. So suppose the next word is always there when the program comes back to its `pull`, `T`
clocks after the last time. Then each frame begins when the one before it ends, and the pins never rest. That is
`Drawing.fed_on_pins`: the frames follow each other without a gap, for any number of words, if no word is late and none
is written before the FIFO has room for it. That no word is lost is part of the theorem this time, and not a condition.

Now draw a frame that is just letters, and let the host fill them in. This program puts the 32 bits of a word on
GPIO 1, each for 11 clocks:

```
00 89a0              pull [9]
01 6001              out pins, 1
02 e93d              set x, 29 [9]
03 6901  next:       out pins, 1 [9]
04 0043              jmp x-- next
05 6001              out pins, 1
```

After 352 clocks it is back at its `pull`, and while that one and its delay run, the last bit is still on the pin. Lean
evaluates this one frame, and out comes `Player.every_waveform`: **for every waveform on a pin, of any length, with its
edges on a grid of 11 clocks, there are words with which the chip plays it.** From reset, the host loads the six
instructions over the SPI pins, switches the machine on and sends a word every 352 clocks. From clock 337 after the
switch the pin has one level after the other, 11 clocks each, up to the last one. Which words are these? The waveform
itself, 32 levels in a word and the first of them in bit 0. At 25 MHz a level lasts 440 ns. It can't be much shorter in
a stream that never ends, because a word takes 326 clocks over SPI, and that is more than 10 for each of its bits.
`every_waveform_eight` says the same for GPIO 0 to 7 together, with four bytes in a word and 88 clocks for each byte.

So a frame whose timing depends on its data, which no drawing can have, can still be sent. A CAN frame with its stuffed
bits is a waveform like any other, once the host has worked out the levels. Two things to know: this is about sending
only, and the host has to keep up. It doesn't have to count clocks for that, because the FIFO has four places.
`every_waveform_fed` is the same theorem for every host that keeps up. It may fill the FIFO before it switches the
machine on, and then it sends its words in any rhythm in which none is late and none is written before there is room for
it. That leaves it four words, or 56 µs, to be early. This window is exact: in the simulated Verilog the waveform is
still right if each word comes at the last moment, and wrong if one of them comes a clock after that or a clock before
there is room. (If a word is late, the last level stays until it's there, but there is no theorem about that.)

The levels can also come from a recording. `tools/draw/replay/replay.py` reads a VCD file, as sigrok and most simulators
write it, moves the edges onto the grid, and makes the words. We tried it with a file of 100 CAN frames from a script,
with random contents and 534 stuffed bits. The simulated Verilog plays them, and sigrok's decoder reads each of them
from its pins. 1,000 random words for each of the two programs come out as the theorems say, too, on every clock, from a
host that sends them exactly every 352 clocks and from one with a random rhythm.

Or from a test. `tools/draw/hardcaml/expect.py` plays the waveforms that Hardcaml has printed into an expect test, and
prints the pins of the simulated chip in the same way. 14 of the 28 public repositories of Jane Street's with Hardcaml
in their name have such pictures, 350 in all. 255 of them have between one and eight signals of one bit that it can
play, and for each of these 750 signals the text is the same as in the test. (The clocks and the buses in a picture are
left out, and [`tools/draw/hardcaml/README.md`](../tools/draw/hardcaml/README.md) says why the other 95 weren't played.)

## And programs that exist already?

They work the other way round. `draw show` runs a program on all payloads at once and prints the picture. Here is a
program for an RP2040 that somebody put on GitHub. The tool sees nothing of it but its 8 words:

```
  out  8  pin8   ____555544443333222211110000zzzzyyyyxxxxwwwwvvvvuuuuttttssssrrrrqqqqppppoooonnnnmmmmllllkkkkjjjjiiiihhhhggggffffeeeeddddccccbbbbaaaa-____
  out  14 pin14  ______--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--__--_____
```

So it sends 32 bits, highest bit first, and the receiver should take them when the clock rises. `draw check` turns this
picture into a theorem about the program.

We did this for all 1,415 programs from GitHub that load. 531 of them change an output while their inputs are high, so
there is something to draw. For all 531 the picture passes `draw check`. We gave 40 of them to Lean as well, chosen with
the public random number from above, and it has checked the theorem for 34. The other six last 1,000 to 4,000 clocks.
One picture of that size took Lean a quarter of an hour and 42 GB, and one of the six was stopped at 46 GB, so we have
left them. That was before the tool also wrote the cells of a picture one by one. Now two with 4,000 clocks take 82 and
72 seconds (60 and 53 of them on the processor) and about 4 GB each, but we haven't gone back to all six yet. A third
one was stopped before it was done.

## What it can't do

The timing of a drawing doesn't depend on the data. Its length is fixed as well, but for the breaks. So bit stuffing and
clock recovery are out, and those programs keep the proofs they have. (To send stuffed bits, let the host work out the
levels and play them, see above.) "Answer only if the address matches" takes a list of drawings and a program that
somebody wrote. The theorems that the tool writes are about one drawing, once from reset or any number of times.
`hears_on_pins` and `draw hear` take several drawings in any order, but the planner only looks for a program for one.
The planner is a simple one: it uses one machine, up to 32 bits each way and the 32 words that there are, and sometimes
it doesn't find a program that a person would. It doesn't have to be trusted, though. Whatever it proposes, Lean checks.

A few premises are easy to overlook. Input pins that have no line in the drawing are high, and all input pins are high
until the machine is on. The words that come in are those in the RX FIFO when the drawing is over. In the theorem about
one drawing nobody reads them over SPI, in the ones about many drawings the host does. Everything is in whole clocks
behind the two flip-flops of the synchronizer, so nanoseconds, metastability (what a flip-flop does when its input
changes right at the clock) and voltages are somebody else's theorem.

And of course the drawing is what the theorem says. If the drawing is wrong, the theorem is true and useless :)

## Where things are

| | |
| --- | --- |
| `lean/Wave/Mix.lean`, `Run.lean` | runs that can be added, and rows that may last longer |
| `lean/Wave/Drawing.lean`, `Text.lean` | what a drawing is and what it means: `Shows` for the outputs, `Fits` for the inputs |
| `lean/Wave/Check.lean`, `Sound.lean` | the check, and `Drawing.sound`: what it proves about the model |
| `lean/Wave/Pins.lean` | `Drawing.on_pins`: the same at the pins of the Verilog, from reset; `Drawing.exists_input`: there are such inputs for every drawing whose input lines don't contradict each other (`Drawing.possible`) |
| `lean/Wave/Again.lean`, `Follow.lean`, `Home.lean`, `Frames.lean` | the check of the next frame, and `Drawing.Again.stream`: what it proves about the model |
| `lean/Wave/Stream.lean` | `Drawing.Repeats` says what any number of frames means at the pins, and `Drawing.frames_on_pins` proves it |
| `lean/Wave/Gapless.lean`, `Player.lean` | `Drawing.fed_on_pins`: frame after frame without a gap, for every host that keeps up; `Player.every_waveform` and `every_waveform_fed`: so there are words for every waveform, of any length |
| `lean/Wave/Listen.lean` | `Hears` says what any sequence of drawings means when the wires decide which one comes next, and `hears_on_pins` proves it |
| `lean/Wave/TwoBytes.lean` | an example of each: two bytes sent and two bytes heard, back to back |
| `lean/Wave/Address.lean` | a device that answers when it is called by its address and is silent otherwise |
| `lean/Wave/Link.lean` | `Drawing.heard`, the drawing for the other end, and `Drawing.arrives` for two chips |
| `lean/Wave/Drift.lean`, `Clocks.lean` | `Drift` says how far two clocks may drift apart, `Drawing.heardApart` is what the other end can still rely on then, and `Drawing.arrives_apart` is for two chips with a clock each |
| `lean/Wave/Page.lean`, `Meets.lean` | `read`, the parser for your text file, `Says`, the form of a theorem about it, and what such a theorem says in each case |
| `lean/Wave/Uart.lean`, `Tolerance.lean` | the shipped UART, its receiver with any number of bytes, and four wrong drawings that the check refuses |
| `lean/Wave/Synth.lean`, `lean/Draw.lean` | the planner and the tool, not trusted |

`lake build Wave draw` checks and builds all of it, and `lean/Wave.lean` fails if a theorem uses an axiom that it
shouldn't.
