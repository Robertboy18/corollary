# Jane Street's test pictures, as programs with a theorem

Jane Street’s Hardcaml tests already contain timing diagrams as text. Can [`draw`](../README.md) turn them into programs? Here’s the first diagram from the [UART test](https://github.com/janestreet/hardcaml_hobby_boards_kernel/blob/501b826f953fa1c2db6447d23b48d3f6af3cf7c6/test/test_uart.ml), with `data_in_ready` left out.

```
│clock││┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──┐  ┌──│
│     ││   └──┘  └──┘  └──┘  └──┘  └──┘  └──┘  └──┘  └──┘  └──┘  └──┘  └──┘  └──┘  └──┘  │
│txd  ││      ┌─────┐           ┌───────────┐     ┌─────────────────                     │
│     ││──────┘     └───────────┘           └─────┘                                      │
│     ││────────────┬─────────────────────────────┬─────┬─────┬─────                     │
│sm_tx││ Start      │Data                         │Stop │Comp.│Start                     │
│     ││────────────┴─────────────────────────────┴─────┴─────┴─────                     │
```

`drawings.py` reads it and writes two drawings:

```
cell 4                              cell 217
out 1 txd -__--_---                 out 1 txd -_abcde--
```

The left one has the levels as they are printed. In the right one every clock in which the state machine says `Data` has
become a letter, so it is about every word and not only the one in the test. With 217 clocks for a bit it is a UART at
115,200 baud. For each of them `draw prove` looks for a program, and Lean checks the theorem: from reset, with the
program loaded over the SPI pins, the pins of Corollary's Verilog show this drawing.

The file has seven pictures with a UART pin. They give 13 drawings, and all 13 have a program and a theorem:

| picture | the test | with letters | as it is printed |
|---|---|---|---|
| 1, `tx_5n1` | 5 bits, no parity, one stop bit | 6 instructions, for all 32 words | 5 instructions |
| 2, `tx_9n1` | 9 bits, no parity, one stop bit | 6 instructions, for all 512 words | 7 instructions |
| 3, `tx_6n2` | 6 bits, no parity, two stop bits | 6 instructions, for all 64 words | 5 instructions |
| 4, `tx_7e1` | 7 bits, even parity, one stop bit | 6 instructions, for all 128 words, each with both values of the parity bit | 7 instructions |
| 5, `tx_7o1` | 7 bits, odd parity, one stop bit | 6 instructions, for all 128 words, each with both values of the parity bit | 7 instructions |
| 6, `rx_5n1` | the receiver: 5 bits, no parity, one stop bit | 5 instructions, for all 32 words | no drawing, there is only one word to receive |
| 7, `tx_two_6n1` | the transmitter drives the receiver: two frames of 6 bits | 11 instructions, for all 4,096 words | 13 instructions |

`word` in the last column of [`results.tsv`](results.tsv) means that there is a second theorem, about any number of
frames one after the other, each started by a word of the host. [The page of the tool](../README.md) explains the
numbers there. 11 of the 13 have it. A frame in it need not be the whole picture: `word 1768/1954` for `tx_5n1_letters`
says that at least the first 1,768 of the 1,954 clocks are over before the next frame can move a pin, if its word comes
early, and that the line is at rest in the others. `wires`, for the receiver, is a second theorem as well, about
pictures that come in on the wire one after the other. `tx_two_6n1_letters` only has the theorem about one picture. That
table is what `judge.py` writes. It doesn't take the tool's word for it: it states each theorem again in a file of its
own, and Lean has to accept that too.

Here is what we changed, and what the theorems don't say:

* **The first clock of each test is its reset**, and it is left out. The other clocks are cells, one for one.
* **Two pictures got a cell of rest.** The test of the receiver begins with the start bit, so there is one in front of
  it. The picture with two frames is cut off at its right edge, so there is one behind it.
* **The host works out the parity bit.** A program that plays a drawing can't compute anything from the data, so in
  `tx_7e1` and `tx_7o1` the parity bit is a letter of its own, `h`, and the host has to send the right one. The theorem
  is about both values of it.
* **It is our chip and not their UART.** The program does what the picture shows. We haven't run their tests or looked
  at whether their circuit is right.

## All their public pictures

There are 28 public repositories of Jane Street's with Hardcaml in their name, and 14 of them have a printed waveform
somewhere, in a test for the most part, but also on a few pages of documentation. That's 91 files with 350 pictures: 83
OCaml files with 338 and 8 pages with 12. (We only looked in these 28 repositories. [`public.tsv`](public.tsv) has the
91 files, each with its commit and its hash.) What does the chip make of them?

[`expect.py`](expect.py) plays a picture as it is. It doesn't look for a program, because there is one for all of them:
the five instructions of `Player.every_waveform_eight` in [Player.lean](../../../lean/Wave/Player.lean), which put
whatever the host sends on eight pins. The host sends the picture, four clocks of the test in each word. When Icarus
Verilog has simulated the chip, the script prints the levels of its pins with the characters that Hardcaml uses, and
compares this with the text in Jane Street's file. So this is their expected output, and our pins have to match it,
character for character, in the two rows of every signal that was played:

| pictures | |
|---:|---|
| 255 | **the same text**, for all of their 750 signals of one bit besides the clocks |
| 44 | not played: no signal of one bit besides its clocks |
| 18 | not played: printed too small to see every edge |
| 17 | not played: more than eight signals of one bit |
| 16 | not played: a signal with X or Z |

All 255 that can be played are the same text in these rows. They have 3,078 steps together, each of them 88 clocks on
our pins, and none of the 270,864 clocks differs. [`public_results.tsv`](public_results.tsv) has every picture. Some
things to know about it:

* **The theorem was there already.** `Player.every_waveform_eight` is about all words, so it holds for these pictures
  without looking at them. The simulation is a second opinion, and it checks the script too, which reads the text and
  prints it again.
* **It's slow.** One clock of the test takes 88 clocks of ours, 3.52 µs at 25 MHz. If a signal changes in the middle of
  a clock, as in some tests with two clocks, a step is a part of the clock.
* **It isn't the whole picture.** The clocks of a test and its wider signals are left out, and so is what stands between
  the signals, such as names and notes. Only the rows of the signals that were played are compared.
* **Two things come from the picture itself.** One is how many characters a clock takes and where a row ends. The other
  is the level in front of the first clock: some rows begin with the character of an edge, so the signal had the other
  level before, and our pins haven't seen that.
* **The host has to keep up**, one word for each 352 clocks. The 13 programs above don't need that. They have the
  picture in them, and only the letters come from the host.

A picture shows the inputs of a circuit as well as its outputs. So this could also play the inputs of a test to a real
circuit, but we have only simulated it.

## With a test of your own

`expect.py` takes any file with such pictures, and with `--out` it writes the program and the words for the host:

```
$ python3 tools/draw/hardcaml/expect.py play /tmp/js/test_uart.ml --out words.json
17 signals in 91 steps; 0 of 8,008 clocks differ on the pins
/tmp/js/test_uart.ml, picture 1, 2 signals: the same text
/tmp/js/test_uart.ml, picture 2, 2 signals: the same text
...
```

If you want a program that has the picture in it, or letters for the data, look at the signals first:

```
$ python3 tools/draw/hardcaml/drawings.py show /tmp/js/test_uart.ml
picture 1
  txd          _-__--_---  or  _-_abcde--
  data_        _-_______-  or  _-abcde__-
picture 2
...
```

`show` prints every signal of one bit in every picture of the file, one character for each clock, with `?` for an X and
`.` for a Z. If a signal changes in the middle of a clock, a character is a part of a clock, and `show` says how many
there are. If the picture has a line for a state machine (`sm_...`), there is a second version with a letter in each
clock that it calls `Data` or `Parity`. It does that for every signal, so take it only where the signal carries the
data, and put the letters in yourself if your states have other names. Then write `out 1`, `in 2` or `pull 3` in front
of the lines that belong on a pin and `cell` with the number of clocks above them, and give the file to `draw prove`. If
it finds a program, you get firmware for the chip, and a proof that it does what your test expects.

## To run it again

```
mkdir -p /tmp/js && curl -sSfL -o /tmp/js/test_uart.ml https://raw.githubusercontent.com/janestreet/hardcaml_hobby_boards_kernel/501b826f953fa1c2db6447d23b48d3f6af3cf7c6/test/test_uart.ml
echo "fb9424355db1945462b6e309417e0d41ec72abfc9abc0a2992f92bbd9078738a  /tmp/js/test_uart.ml" | sha256sum -c
python3 tools/draw/hardcaml/drawings.py write /tmp/js/test_uart.ml tools/draw/hardcaml
git status --short tools/draw/hardcaml                          # prints nothing: these are the drawings in this folder
cd lean && lake build draw Wave
python3 ../tools/draw/judge.py ../tools/draw/hardcaml /tmp/js/out                   # the 13, a few minutes, up to 3.3 GB for each Lean process
python3 ../tools/draw/judge.py ../tools/draw/hardcaml/wire /tmp/js/link --link      # two chips, see LINK.md
cd .. && python3 tools/draw/hardcaml/expect.py fetch /tmp/js/public                 # all 91 files, each from its commit, a few seconds
python3 tools/draw/hardcaml/expect.py public /tmp/js/public                         # needs Icarus Verilog, 20 seconds
git status --short tools/draw/hardcaml                                              # and again it prints nothing
```

The drawings in this folder are made from Jane Street's file, which is under the MIT license;
[THIRD_PARTY_NOTICES.md](../../../THIRD_PARTY_NOTICES.md) has its text. Of the other 90 files there is only a list here,
with their commits and hashes ([`public.tsv`](public.tsv)).
