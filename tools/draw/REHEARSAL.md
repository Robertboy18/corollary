# Rehearsal of the draw

This was a dry run of the [public trial](TRIAL.md). A script used a public random number to generate protocols, then gave [`draw`](README.md) one try at each.

These numbers were written down before the round (drand publishes a random number in each of its rounds), in the commit
that fixes the generator and the tool:

* 100 protocols;
* the first round of the drand default chain at or after 2026-12-26 22:40:00 UTC;
* 1,800 seconds for each call of the tool and of Lean.

I hadn’t published the commit before the round, so you can’t verify the timing independently. That’s why I’m calling this a rehearsal.

## What came out

The round was 6763126, with the randomness `b62c2502da78c576642de9b79b3d7078bb63d3addedc8504cc2d960f137c5f99`
(`https://api.drand.sh/public/6763126`). `python3 trial.py <randomness> 100 <directory>` gives the same 100 pictures
again.

**100 of 100 passed**, none was refused and none failed (`rehearsal.tsv`): 24 wires, 30 clocked links, 15 shared lines,
16 open drain slots and 15 parallel buses. The programs have 3 to 26 instructions, 11 on average. The check of one
program takes between 5 and 349 runs, and the largest covers 2^348 combinations of payload and input levels with them.
For all 100 together the tool and Lean used 21 minutes of processor time.

These are three of them, and nobody had seen them before the round:

```
# 37: the chip opens every slot on an open drain line, writes 8 bits and reads 4
pull 2 line --__hhhh-__gggg-__ffff-__eeee-__dddd-__cccc-__bbbb-__aaaa-__-----__-----__-----__-------
in   2 dev  ------------------------------------------------------------?iii?--?jjj?--?kkk?--?lll?--

# 64: a clock with two data lines each way
out  7 clk   -----_-_-_-_-_-------
out  5 dout0 ??????aacceegg???????
out  6 dout1 ??????bbddffhh???????
in   2 din0  ??????iikkmmoo???????
in   3 din1  ??????jjllnnpp???????

# 97: a clock, a select line and one data line for both directions, with one clock to turn around
out  6 sel  --_________________________________________________---
out  7 clk  ----_-_-_-_-_-_-_-_-_-_-_-_-_-_-_-_-_-_-_-_-_-_-_-----
out  5 dio  ..??aabbccddeeffgghhiijjkkll..........................
in   5 dev  ----------------------------?????u?t?s?r?q?p?o?n?m?---
```

The same 100 programs were then played on the Verilog in the simulator Icarus Verilog with `simulate.py`, 20 times each
with random payloads, random levels for every `?` and random lengths for the breaks: 100 of 100 did what is drawn, with
507,065 pin levels and 3,400 received words compared.

The tool has changed since the round ([`SIGROK.md`](SIGROK.md), [`docs/DRAWINGS.md`](../../docs/DRAWINGS.md)), and its
files look different now. We compared all 100 with the files of the round. In every one of them the program and its
configuration, the extra clocks of the first cell and the words of the host are the same, and so is what the theorem
`on_pins` says about the picture. Two things are new:

* In the round each file had a copy of its picture that the tool had written. Now it includes the picture file, and Lean
  reads that itself. `judge.py` also states the theorem a second time, in a file of its own.
* 85 of the files have a theorem about any number of frames, `frames`. For 73 of them it is the host that starts a
  frame. With 72 of these the next frame cuts nothing off, even if the host, once the machine is on, sends one word
  right after the other, because the picture is over before the next frame moves a pin. With the other one, `p043`, it
  can cut off clocks at the end of the picture, but only clocks in which every output is at rest, and none of the first
  337 of 361. All of this is about the clocks of the session. It has to last until the program waits for its next word,
  and if it ends right then, the end of the last picture may not be in it. For 12 it is the wires, and there every
  picture is there in full. (["And the next frame?"](../../docs/DRAWINGS.md#and-the-next-frame) and ["What if somebody
  else decides when?"](../../docs/DRAWINGS.md#what-if-somebody-else-decides-when) in `docs/DRAWINGS.md`.)

`rehearsal.tsv` is from a run of `judge.py` with the tool as it is now, on the same 100 pictures. All 100 pass again.
Its columns are those of the round, with other seconds and one new column for the frames. We also played them in Icarus
again, this time each picture twice, the second time with another payload and without a reset. All 100 programs did what
is drawn both times, also the 15 without `frames`: 1,014,401 pin levels and 6,800 received words.

The planner, the part of the tool that looks for programs, had been tried before on 620 protocols from six other seeds,
and it was changed until almost all of them worked. So 100 of 100 is what one should expect here. The number that nobody
chose is the seed, not the kind of protocol.
