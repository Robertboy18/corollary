#!/bin/sh
# Import the pico-examples Manchester sender and receiver unchanged.
# Each bit has a midpoint transition, so the signal carries its own clock.
#
#   usage: tools/examples/manchester.sh [output directory]      (default: tools/examples)
#
# The options say what manchester_tx_program_init and manchester_rx_program_init do in the C code of
# the .pio file. This needs pioasm (tools/build_pioasm.sh).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here}
src=$here/../pio/pico-examples/manchester_encoding.pio

# The transmitter: TX is the side-set pin, low and driven before the start. The output shift
# register (OSR) shifts to the right with autopull, and the program starts at its public label
# `start`.
python3 "$here/../pio2corollary.py" "$src" -p manchester_tx --pin tx=0 \
    --sideset-pins tx --set-pins tx 1 --out-shift right auto 32 \
    --init "set pins, 0" --init "set pindirs, 1" --entry start \
    -o "$out/manchester_tx.json"

# The receiver: RX is the IN pin and the jump pin, an input. The input shift register (ISR) shifts
# to the right with autopush. X is 1 and Y is 0, and the machine waits for the line to rise, which
# is the first bit.
python3 "$here/../pio2corollary.py" "$src" -p manchester_rx --pin rx=1 \
    --in-pins rx --jmp-pin rx --set-pins rx 1 --in-shift right auto 32 \
    --init "set pindirs, 0" --init "set x, 1" --init "set y, 0" --init "wait 1 pin 0" \
    -o "$out/manchester_rx.json"
