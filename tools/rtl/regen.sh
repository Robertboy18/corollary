#!/bin/bash
# Regenerate lean/Rtl from src/.
#
#     [ROOT=<repository>] YOSYS=<yosys 0.55> [Z3=<z3>] ./regen.sh
#
# Yosys turns the Verilog into a netlist, a list of cells and registers. tolean.py writes the
# netlist as Lean definitions, and mkeq.py, mktop.py and mkwrites.py write the theorems about them
# that follow a pattern. With Z3 set, check_smt.py also proves that the Lean netlists are equal to
# Yosys's own SMT-LIB export, whatever the bits are that the Verilog leaves open.
#
# CI runs this and then demands that `git status --porcelain lean/Rtl` prints nothing. So the
# netlists in the repository are always those of the Verilog in the repository.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "${ROOT:-$HERE/../..}" && pwd); YOSYS=${YOSYS:-yosys}
R=$ROOT/lean/Rtl; W=$(mktemp -d); cp "$ROOT"/src/*.sv "$HERE"/*.ys "$W"; cd "$W"
for k in 0 1 2; do sed "s/SM_ID 0/SM_ID $k/; s/sm0.json/sm$k.json/" sm.ys > sm$k.ys; "$YOSYS" -q sm$k.ys; done
"$YOSYS" -q fifo.ys; "$YOSYS" -q top.ys
tolean() { python3 "$HERE/tolean.py" "$@"; }
tolean sm0.json corollary_sm Rtl.Sm0 "$R/Sm0.lean" "write:Rtl.Sm:$R/SmTypes.lean"
tolean sm1.json corollary_sm Rtl.Sm1 "$R/Sm1.lean" use:Rtl.Sm:Rtl.SmTypes
tolean sm2.json corollary_sm Rtl.Sm2 "$R/Sm2.lean" use:Rtl.Sm:Rtl.SmTypes
tolean fifo.json corollary_fifo Rtl.Fifo "$R/Fifo.lean"
tolean top.json tt_um_robertboy18_corollary Rtl.Top "$R/Top.lean"
tolean top.json corollary_host_spi Rtl.Spi "$R/Spi.lean"
for k in 0 1 2; do
  gen() { python3 "$HERE/mkeq.py" "$R/Sm$k.lean" Rtl.Sm$k $k "$R/Sm${k}_$1.lean" "${@:2}" > /dev/null; }
  gen a pc delay exec_pending exec_valid host_exec irq_set_done
  gen b isr_cnt osr_cnt f_txstall f_txover f_rxunder f_rxstall stalled div_count u_tx_pop u_rx_push u_tx_push u_rx_pop rxf_rdata instr_o irq_o
  gen c x y; gen d isr; gen e osr; gen f crc; gen g pins_out_o pins_dir_o; gen h u_rx_wdata
done
python3 "$HERE/mktop.py" "$R"; python3 "$HERE/mkwrites.py" "$R"
if [ -n "${Z3:-}" ]; then
  check() { python3 "$HERE/check_smt.py" "$YOSYS" "$Z3" "$@"; }
  check fifo.json corollary_fifo "$R/Fifo.lean"
  check top.json corollary_host_spi "$R/Spi.lean"
  check top.json tt_um_robertboy18_corollary "$R/Top.lean"
  for k in 0 1 2; do check sm$k.json corollary_sm "$R/Sm$k.lean" "$R/SmTypes.lean"; done
  # Does the check notice a mistake? It has to refuse Fifo.lean after the edit $2, with a message that has $1 in it.
  refuses() {
    sed "$2" "$R/Fifo.lean" > Fifo.lean
    if cmp -s Fifo.lean "$R/Fifo.lean"; then echo "no such line: $2"; exit 1; fi
    if check fifo.json corollary_fifo Fifo.lean > refused.txt 2>&1 || ! grep -q "$1" refused.txt; then
      cat refused.txt; echo "check_smt.py must refuse Fifo.lean after $2"; exit 1; fi
    echo "refused, as it must be, after $2: $(tail -n 1 refused.txt)"
  }
  refuses 'the outputs of the text' '/ def out_level /d'
  refuses 'DIFFERENT' '/ def n6 /s/ + / - /'
  refuses 'unread line' 's/ def out_full (i : In)/ def out_full {i : In}/'
  # These two lines begin and end like a comment. In the first Lean still reads a definition, and the second goes on in the next line.
  refuses 'unread line' 's|^/-! # .* -/$|& def hidden := 1 /- -/|'
  refuses 'unread line' 's|^/-! # |&/- |'
fi
