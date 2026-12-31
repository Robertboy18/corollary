#!/usr/bin/env python3
"""Record the uart_tx run from run.sh for docs/figures.

    figure.py <directory with uart_tx.in and uart_tx.rtl> <out.run>

The levels are those of the Verilog in Icarus Verilog. Each line is a stretch of clocks in which the
four pins stay as they are.
"""
import itertools, sys

folder, out = sys.argv[1:3]
ui = [int(line[:2], 16) for line in open(f"{folder}/uart_tx.in")]
rtl = [[int(x, 16) for x in line.split()] for line in open(f"{folder}/uart_tx.rtl")]
assert len(ui) == len(rtl)
pins = [(u & 1, u >> 1 & 1, u >> 2 & 1, o >> 1 & 1 if oe >> 1 & 1 else "z") for u, (o, oe, *_) in zip(ui, rtl)]
with open(out, "w") as f:
    f.write("# The run uart_tx of tools/rtl/sim/run.sh from the end of reset, as written by tools/rtl/sim/figure.py\n"
            "# clocks SCK MOSI CS_n TX, and z where the chip does not drive TX\n")
    for level, stretch in itertools.groupby(pins):
        f.write(f"{len(list(stretch))} {' '.join(map(str, level))}\n")
