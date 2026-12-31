# Diagrams in WaveDrom

[`wavedrom.py`](wavedrom.py) converts a [WaveDrom](https://wavedrom.com) timing diagram into a [drawing](../README.md#the-picture) for `draw`. Let’s try a byte over SPI from [`example.json`](example.json).

```
{ signal: [
  { name: 'cs_n', wave: '10.......1' },
  { name: 'sck',  wave: '0n.......0' },
  { name: 'mosi', wave: '0========0', data: '7 6 5 4 3 2 1 0' },
]}
```

```
$ (cd lean && lake build draw Wave)
$ python3 tools/draw/wavedrom/wavedrom.py prove tools/draw/wavedrom/example.json /tmp/wavedrom
$ cat /tmp/wavedrom/example_1.txt
# example
cell 16
out 0 cs_n --________________--
out 1 sck ___-_-_-_-_-_-_-_-__
out 2 mosi __aabbccddeeffgghh__
$ (cd lean && lake env lean /tmp/wavedrom/example_1.lean)
```

`draw prove` finds a program of ten instructions, and the theorem is the usual one: from reset, for each of the 256
bytes, the RTL pins show this picture on every clock. Without a program it says why.

## How a diagram is read

The chip plays every line of the diagram.

| in the diagram | on the pin |
|---|---|
| `p` `n` | high and then low, low and then high |
| `0` `l` `d`, `1` `h` | low, high |
| `=` and `2` to `9` | one bit that the host chooses. The same label on the same line is the same bit |
| `x` | doesn't matter: the theorem says nothing about it |
| `z` `u` | nobody drives the line |
| `.` and the gap `\|` | as before |

A period is two cells if the diagram has a clock or a line that is shifted by a part of a period, and one cell
otherwise. `--cell` says how many clocks a cell lasts, 16 if you don't. If a bus is drawn as one line, one wire of it is
played. More than 15 lines, more than 32 bits or more than 8 lines that somebody lets go are too much for this tool. The
chip has 15 pins that it can drive and can let go of 8 of them, and the planner of `draw` has the host send one word of
32 bits for a picture.

WaveDrom doesn't say which line is on which pin, and that matters to our planner: its `out` instruction reaches pins
that are next to each other. So the script writes the picture in up to three ways, and the first one with a program
counts. First it takes the lines as they come. Then it puts the lines with bits next to each other. Then it also lets
the host send the constant levels that follow the bits on these lines, and where the level doesn't matter it repeats the
bit beside it.

## Sixty diagrams that nobody drew for this chip

Most of our drawings were made by us, or by AI agents that we asked. What does the tool do with pictures that people
drew for themselves? We searched GitHub for WaveDrom files on 27 December 2026 (`wavedrom signal wave extension:json`
and `"signal" "wave" "name" extension:json5`, 994 different files) and shuffled the list with a fixed seed. Then we went
through it, one diagram for each repository, until we had 60 files with a list of at least two waves. That took 319
files from 182 repositories. [`sample.tsv`](sample.tsv) has these 319 in this order, with their hashes and what became
of each: 256 have no list of signals, and 3 have fewer than two waves. (The rest of the 994 isn't in there, and the
search finds other files on another day. So the draw can be checked from the first of the 319 on, but not repeated from
the search on.) How a line is read, the 16 clocks for a cell and the order of the lines (the first way above) were
written down before the first run.

| | diagrams |
|---|---|
| more than 32 bits (7) or more than 15 lines (5) | 12 |
| a program and a theorem, with the lines as they come | 18 |
| with the lines that have bits next to each other | 4 more |
| with constant levels from the host | 2 more |
| no program found | 24 |
| a program that Lean doesn't accept | 0 |

So it's 24 of the 48 that aren't too big. The number to trust is 18, because the first way was written down in advance.
We added the other two after we had seen why diagrams were refused. (In the very first run Lean had 300 seconds for
each, on a machine that was busy with other things, and only 7 of the 18 were through by then. With more time it
accepted the same programs for the other 11.) [`results.tsv`](results.tsv) has a row for each diagram.

Some context for these numbers:

* Many of these diagrams show a bus inside a chip, such as a handshake with `valid` and `ready`. Nobody needs those on
  pins. And the chip plays all lines, also those that the other side would drive. So this tells you which pictures the
  tool can handle, and it's no list of protocols.
* 4 of the 24 have no bit to choose, so their theorem is about one waveform. The others have between 1 and 27.
* Why is there no program for the other 24? The planner works with one of the three machines. For 9 of them it would
  need two instructions in the same clock, and for 4 more than the 32 that there are. It also can't let lines with bits
  go at different times (4), and the constant levels that the host has to send make more than 32 bits of some diagrams
  (4). The last three have one reason each. One of them is diagram 43, with 4,015 cells, for which there was no answer
  in the 900 seconds that each call has, so that says nothing about whether there is a program.

The diagrams belong to the people who drew them. We don't copy them into this repository, and the script fetches them by
hash:

```
python3 tools/draw/wavedrom/wavedrom.py fetch /tmp/diagrams                    # the 60, with `gh`
python3 tools/draw/wavedrom/wavedrom.py sample /tmp/diagrams /tmp/wavedrom     # each with `draw prove` and Lean, writes results.tsv; 46 minutes with --jobs 3, nearly all of it for diagram 43, which gets no answer
```

A file whose repository is gone can't be fetched any more, and the script names it.
