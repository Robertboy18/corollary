#!/bin/bash
# Simulate one example per pin theorem and compare the predicted outputs.
#
#     ROOT=<repository> ./run.sh        after `lake build RtlPins`; needs iverilog
#
# The theorems in lean/RtlPins are about the netlist in Lean. Here Icarus Verilog simulates the
# Verilog itself, together with the device at the other end, from the inputs that Dump.lean writes
# for each theorem. This is a test and not a proof. If the netlist in Lean weren't the chip in src/,
# it would show here.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "${ROOT:-$HERE/../../..}" && pwd); W=$(mktemp -d)
(cd "$ROOT/lean" && OUT="$W" lake env lean "$HERE/Dump.lean")
cd "$W"; iverilog -g2012 -o tb.vvp "$HERE/tb.v" "$ROOT"/src/*.sv
for f in *.in; do
  t=${f%.in}; n=$(wc -l < $t.in); vvp tb.vvp +in=$t.in +out=$t.rtl "+n=$n" > $t.log
  # the last column of the theorem's file is MISO, with an x where no theorem gives its level
  paste -d' ' $t.lean $t.rtl | awk -v t="$t" '$1 != $5 || $2 != $6 || $3 != $7 || ($4 != "x" && $4 != $8) { print t ": clock " NR-1 " differs: " $0; bad = 1; exit }
    $4 != "x" { m++ } END { if (bad) exit 1; printf "%s: %d clocks, all 23 output signals equal", t, NR; if (m) printf ", and MISO at %d edges of SCK", m; print "" }'
done
