# The netlist of the layout

The Lean proofs cover the Verilog. By the time you have a layout, you’re looking at gates and wires. Do they still implement the same circuit? And if something changed, would the tests catch it?

| script | question | answer |
|---|---|---|
| `equal.py` | Is the netlist still the circuit of the Verilog? | Yes: 7,894 of 7,894 comparisons, for all values of the registers and the inputs |
| `delays.py` | Does it still do the right thing with the delays of its cells and wires? | In our 32 scenarios it does, at the slow and at the fast corner (the slowest and the fastest silicon, voltage and temperature that there are numbers for): no output differs from the model in any of 642,943 clocks, and all 6,976 bits that the host reads are right |
| `faults.py` | How much of the circuit do our checks see? | 4,744 of 5,110 random faults change something in some state. The scenarios find 2,964 of these (62 %). 87 more are changed reset values, one clock from random states finds 1,665, and a comparison for all states the last 28. It also shows that the other 366 faults change nothing |

All of this is about the netlist that GitHub's runner built from the files that are in `src/` now, in run 52039677341 of
the `gds` workflow. `tt_um_robertboy18_corollary.v` in its artifact `tt_submission` has the SHA-256
`84b7b21b0f603952804e13b680197e1a07b83929d0dfac1beefbebfbfe567a49`, and the flow on our own machine gives the same file,
byte for byte. The delays are from the artifact `GDS_logs` of the same run. The `gds` workflow runs `equal.py` and
`delays.py` again for each layout that it builds, `equal.py` with four changed netlists and not with 40. The `test`
workflow plants 511 faults on each push, other ones each time. Such a run also fails if a fault is left open, or if the
delay file has no number for a path through a cell or for a wire.

## To run them

```
gh run download 52039677341 -n tt_submission -D /tmp/tt     # tt_submission/tt_um_robertboy18_corollary.v, or build the layout again
gh run download 52039677341 -n GDS_logs -D /tmp/logs        # runs/wokwi/final/sdf
tools/netlist/pdk.sh /tmp/pdk                               # three files of IHP's open PDK, at the commit that the layout was made with

n=/tmp/tt/tt_submission/tt_um_robertboy18_corollary.v
python3 tools/netlist/equal.py $n /tmp/pdk/sg13cmos5l_stdcell_typ_1p20V_25C.lib             # a minute and a half
python3 tools/netlist/equal.py $n /tmp/pdk/sg13cmos5l_stdcell_typ_1p20V_25C.lib --plant 40 --seed 40  # 40 changed netlists too, 20 minutes of processor time
for c in slow_1p08V_125C fast_1p32V_m40C; do
  python3 tools/netlist/delays.py $n /tmp/pdk /tmp/logs/runs/wokwi/final/sdf/nom_$c/*.sdf ${c%%_*} --out delays_${c%%_*}.tsv      # 103 minutes of processor time each
done
python3 tools/netlist/delays.py $n /tmp/pdk none zero       # the same without delays, 18 minutes of processor time
python3 tools/netlist/test_delays.py                        # does delays.py notice a missing delay? On four made-up cells, a few seconds
python3 tools/netlist/test_delays.py $n /tmp/pdk /tmp/logs/runs/wokwi/final/sdf/nom_slow_1p08V_125C/*.sdf      # and on this layout, a minute or two
sed 's/sg13cmos5l_nand2_1 _21008_ /sg13cmos5l_nor2_1 _21008_ /' $n > /tmp/changed.v          # one NAND gate becomes a NOR gate
python3 tools/netlist/delays.py /tmp/changed.v /tmp/pdk none zero --out changed.tsv          # and this has to end with an error, after about as long
python3 tools/netlist/faults.py --jobs 4 --out faults.tsv   # needs only src/ and scenarios/; 35 minutes of processor time
```

They need Python 3.9 or later, Yosys (0.55 here, as `yowasp-yosys` from PyPI, `YOSYS` says which), Icarus Verilog 13 for
the delays, and a C compiler for the delays and the faults.

## Is it the same circuit?

`equal.py` has Yosys read both sides. The Verilog becomes 69,713 gates and 2,702 registers, without any optimization. In
the netlist each cell is replaced by its function in the library of the PDK (the factory's files for this process),
which gives 59,244 gates and 2,584 registers. Then every register is cut open: its output becomes a free input that both
sides share. For each of the 2,584 registers the script compares the next value, the reset and the clock, and it
compares the 24 output pins. The other 118 registers of the Verilog are the configuration of the fourth machine, which
isn't built. They have to stay at their reset value, and that is a comparison too. Together these are 7,894, and ABC,
the logic tool inside Yosys, shows each of them for all values of the registers and the input pins at once. The reset
values are compared as well. So from reset on the two circuits do the same on every clock, whatever comes in.

Three things about it:

* The Verilog leaves 20,221 bits open (`x`), such as the outputs that the 118 registers of the missing machine would
  have had. Each one is a free input here, so the result holds whatever they are.
* The cells have only flip-flops that start at 0. A register that starts at 1 is stored inverted, in a flip-flop that
  has lost its name: these are 35, and the script finds out by evaluating both sides which one belongs to which
  register. If it got a pair wrong, the comparison would fail.
* Would it notice a difference? `--plant 40` changes one gate or one connection of the netlist's side, 40 times, and 39
  times the comparison fails ([`equal.txt`](equal.txt)). The other change makes no difference: an OR gate in a
  multiplexer becomes an XOR gate, and its two inputs are never 1 at the same time.

This is no theorem in Lean. It trusts Yosys to read both files, ABC, and the functions in the PDK's library. The proof
about the Verilog trusts Yosys's reading of the Verilog already. It says nothing about time, and the step from the
netlist to the shapes on the masks is checked by the layout flow (LVS, layout versus schematic), not here.

## With the delays of the layout

The layout flow writes how long each cell and each wire takes, for three corners, each into a file in SDF, the standard
delay format. `delays.py` puts these numbers into the PDK's own models of the cells and plays all 32 scenarios in Icarus
Verilog, with a clock of 40 ns: 642,943 clocks. In each one it compares 23 of the 24 outputs with the Lean model, one
nanosecond before the next clock edge, and MISO in the clocks in which SCK rises.

| corner | clocks | outputs that differ from the model | bits read on MISO | wrong | the latest change of an output after a clock edge |
|---|---|---|---|---|---|
| slow: 1.08 V, 125 °C | 642,943 | 0 | 6,976 | 0 | 4.6 ns |
| fast: 1.32 V, -40 °C | 642,943 | 0 | 6,976 | 0 | 2.0 ns |

What it leaves out:

* Icarus knows no `ifnone` and no delay that depends on the other inputs of a cell. So each pair of an input and an
  output has one delay, the largest of its cases at the slow corner and the smallest at the fast one.
* It checks no setup or hold times (how long an input has to be stable before and after the clock edge). These are the
  business of the timing analysis in the layout flow, which has no violation in any of the three corners
  ([RESULTS.md](../../docs/RESULTS.md)).
* These are 32 runs, not all runs. For all runs there is the comparison above, and that one has no delays.

Would it notice a difference? We turned one NAND gate of the netlist, `_21008_`, into a NOR gate and played the
scenarios without delays. Now the outputs aren't as in the model in 151,733 of the 642,943 clocks, in 18 of the
scenarios. And 374 of the 6,976 bits on MISO are wrong, in 23 scenarios. In 16 of them it's both, so 25 of the 32
scenarios notice the change, seven of them only on MISO. [`changed.tsv`](changed.tsv) has the numbers for each scenario.

And a missing delay? Icarus says nothing about an empty one, `() ()`, and a wire with that takes no time at all. So
before anything is played, `delays.py` makes a list of what needs a delay:

* each path from an input to an output in the PDK's models of the 37,130 cells,
* each wire to one of these cells or to an output pin,

for the rise and for the fall. (A reset has only the fall.) Where the delay of a path depends on the other inputs, each
case counts on its own. A multiplexer has three from S to X, two with a condition and one for everything else, and
without one of them the largest could be too small. In this layout these are 404,446, and each needs its number in the
file, otherwise that is the end of the run.

`test_delays.py` takes delays away in 15 ways, one at a time. For example, it puts `() ()` on the only wire to the first
clock buffer or on one of the two wires to a NAND gate, or it leaves out a fall, a wire, a cell, or one of the three
cases of a multiplexer. Each time `delays.py` has to stop and name the missing one. The `gds` workflow does this with
the delay file of each layout before it plays the scenarios.

## How good is the evidence?

`faults.py` puts 5,110 random faults into the circuit of the Verilog, one at a time. The output of a gate is stuck or
inverted, another gate is in its place, one of its inputs comes from another net, a register starts with the other value
or takes the next value of another register. The circuit is what Yosys makes of `src/` before any optimization, and the
bits that the Verilog leaves open are 0 in it. 4,744 of the faults change a reset value, or a next value or an output in
some state. Which check finds them?

| check | faults that it finds | with the rows above |
|---|---|---|
| the 32 scenarios: 23 outputs in each clock, and MISO where the host reads | 2,964 | 62.48 % |
| the reset values of the registers, one by one | 87 more | 64.3 % |
| one clock from each of 100,000 random states: the next values of all registers and the pins | 1,665 more | 99.4 % |
| the comparison of the two circuits for all states, for the 394 faults that are left | the last 28 | 100 % |

The first row is what `test/` compares: play scenarios and look at the pins. The second needs no run at all, and
`equal.py` does it too. The third is what `test/tick` does for the state machine. The last one is the kind of check that
`equal.py` is (the netlist and the Verilog): it looks at all states, so it can't miss a fault that changes a next value
or an output in any state. (The theorems of `lean/Rtl`, about the Verilog and the model, are for every run from reset.)

The other 366 of these 394 change nothing in any state, and ABC shows that too. For each of the 28 the SAT solver in
Yosys finds a state in which the two circuits differ. No fault is left open.

Of the 1,780 that the scenarios miss, 1,403 are in the state machines. More than half of these are in the wide parts
that the instructions share, the `case` that picks the result of the instruction and the functions that shift and rotate
a word: no scenario has every instruction with every setting. Of the 28 that not even the random states show, 23 are in
the six lines that compare X, Y or the clock divider with one value.

| where | faults | change something | found by the scenarios | only by the others |
|---|---|---|---|---|
| `corollary_sm.sv` | 3,367 | 3,114 | 1,711 (55 %) | 1,403 |
| `tt_um_robertboy18_corollary.sv` | 1,103 | 1,029 | 860 (84 %) | 169 |
| the reset value or the next value of a register | 260 | 260 | 148 (57 %) | 112 |
| `corollary_fifo.sv` | 194 | 187 | 140 (75 %) | 47 |
| a gate without a line in the source | 132 | 103 | 72 (70 %) | 31 |
| `corollary_host_spi.sv` | 54 | 51 | 33 (65 %) | 18 |

144 of the 260 in the third row are changed reset values. The scenarios find 57 of these, and the other 87 are the ones
above.

The states of the last two checks need not be ones that the chip can reach, and some aren't: in a random state a FIFO
can say that it has seven words, and there is room for four. So some of these faults may never matter in a run from
reset. In both checks the 118 registers of the fourth machine are held at their reset value. And a fault that isn't in
the list, such as two at once, wasn't tried. [`faults.tsv`](faults.tsv) has a row for each fault: what it is, the line
of the Verilog, and which check finds it.

## The files

| file | |
|---|---|
| `circuit.py` | the Verilog and the netlist as gates, and their evaluation with thousands of cases at once |
| `equal.py` | the comparison |
| `equal.txt` | what it printed for GitHub's netlist and for 40 changed ones |
| `stimulus.py` | the scenarios as levels of the pins in each clock |
| `delays.py`, `delays.v`, `split.c` | the runs with delays. `split.c` lets one simulation become several after it has read the delay file, which is most of the work |
| `test_delays.py` | delay files with something missing, and whether `delays.py` stops at each |
| `delays.tsv` | a row for each scenario and corner |
| `changed.tsv` | a row for each scenario, for the netlist with one changed gate and without delays |
| `faults.py`, `faults.c` | the planted faults. `faults.c` runs 512 copies of the chip at once |
| `faults.tsv` | a row for each fault |
| `pdk.sh` | fetches the three files of the PDK and checks them |
