# A public draw where every result is a theorem

It’s easy to pick examples you already know will work. Here a public random beacon picks the protocols, [`draw`](README.md) tries each one automatically, and only a Lean-checked proof counts as a pass. So far there’s been [one rehearsal with 100 protocols](REHEARSAL.md).

## Rules

1. The generator (`trial.py`), the tool (`lean/Draw.lean`, `lean/Wave/`) and the number of protocols are committed and
   published before the round.
2. The round is the first one of the [drand](https://drand.love) default chain after a time that is named in the same
   commit. Its `randomness` is the only input of the generator.
3. For each protocol there is one call of `draw prove`, with a time limit that is named beforehand. Nobody edits a
   picture, a program or the tool.
4. **Pass**: the tool wrote a Lean file and Lean accepts it. Then `judge.py` writes a second one, which includes the
   picture file that the generator made and states the theorem again, and Lean accepts the first file as its proof. So
   the theorem is about the picture that was drawn, whatever the tool took it for. The last line of each file fails if a
   theorem in it depends on an axiom (a statement without a proof) other than the three of Lean's logic and those that
   `bv_decide` adds in the proofs about the netlists. The theorem is about the netlists of the Verilog, from reset,
   through the SPI pins, for every payload, every input that fits the picture and every length of the breaks. (All
   inputs are high until the machine is on.)
5. **Refused**: the tool found no program and gave the reason. **Failed**: Lean rejects the file, or the time is over.
   All three are published for every protocol.

`judge.py` does steps 3 to 5 and writes `results.tsv`.

## What is drawn

Each protocol is of one of five families: a wire and a clocked link come up twice as often as each of the others. All
choices are uniform.

* **Wire**: one line, no clock, sent or received, 2 to 8 clocks per cell. A receiver is promised a level only in the
  middle half of each cell. The line may do anything outside it, and the frame may come at any time. What is drawn:
  * the idle level, high or low;
  * 4 to 16 bits, either end first;
  * for a bit one of the 310 code words of one to four cells made of low, high, the bit and its inverse, with the bit in
    it at least once;
  * a start mark of one to four cells, a stop mark of up to three, and in one case of three a mark of one or two cells
    after every 2 to 8 bits.
* **Clocked**: a clock with one or two data lines out, in or both. The chip makes the clock, or it listens to one. If it
  listens, every half period may last longer, and the chip has one cell of 4 to 8 clocks to answer an edge. What is
  drawn:
  * 4 to 16 bits each way;
  * either idle level, and the data before the first edge or with it;
  * no select line, or one that is active low or high, one to three half periods early and late;
  * up to two clock pulses before the data.
* **Shared**: a clock and one data line for both directions. The chip sends 2 to 12 bits, lets go of the line for one or
  two pulses, and reads 2 to 12 bits from the other side.
* **Slots**: one open drain line. The chip begins every slot. It writes up to 8 bits and reads up to 8.
* **Parallel**: two to four data lines and a strobe, one to four transfers, written or read, the strobe idle low or
  high.

## What it doesn't show

The generator is ours, and it was written by the same hand as the planner. It draws from the kind of protocols that a
picture of fixed length can describe, so there is no bit stuffing, no parity bit that the chip computes and no answer
that depends on the data. A pass is about one frame from reset. (Most files also have a theorem about any number of
frames, but that isn't part of the rules.) A pass says nothing about voltages or nanoseconds.
