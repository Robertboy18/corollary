#!/bin/bash
# Seed one bug per copy of src/ and count mismatches with Lean.
# A missed bug points to a gap in lean/Corollary/Tick.lean’s test vectors.
#
#   ./mutants.sh <vector file>      (from `lake exe corollary tick <seed> <count> <file>`)
#
# Needs iverilog and cocotb on PATH.  Work files go to sim_build/mut/.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
SRC=$HERE/../../src
VEC=$(realpath "$1")
cd "$HERE"
missed=0
mut() {  # name, sed expression on corollary_sm.sv
  local d=$HERE/sim_build/mut/$1
  rm -rf "$d"; mkdir -p "$d"
  cp "$SRC/corollary_fifo.sv" "$SRC/corollary_sm.sv" "$d/"
  sed -i -E "$2" "$d/corollary_sm.sv"
  if cmp -s "$d/corollary_sm.sv" "$SRC/corollary_sm.sv"; then
    echo "$1: the edit did not apply (src/corollary_sm.sv changed?)"; missed=$((missed + 1)); return
  fi
  make SRC_DIR="$d" SIM_BUILD="$d/sim_build" COCOTB_RESULTS_FILE="$d/results.xml" VECTORS="$VEC" > "$d/log" 2>&1
  local n
  n=$(grep -o '[0-9]* vectors, [0-9]* mismatching' "$d/log")
  if python -m cocotb_tools.check_results "$d/results.xml" > /dev/null 2>&1; then
    echo "$1: $n, NOT DETECTED"; missed=$((missed + 1))
  else
    echo "$1: $n, detected"
  fi
}
# host push on a full TX FIFO in the cycle the machine pops it
mut tx_push_when_full    's/wire host_push_ok = txf_we \& \(~tx_full_w \| tx_pop\);/wire host_push_ok = txf_we \& ~tx_full_w;/'
# `mov status` sees the TX level before the autopull of the same cycle
mut status_before_pull   's/status_sel \? rx_level_eff : tx_level_eff/status_sel ? rx_level_eff : tx_level_w/'
# `mov status` sees the RX level before the host pop of the same cycle
mut status_before_pop    's/status_sel \? rx_level_eff : tx_level_eff/status_sel ? rx_level_w : tx_level_eff/'
# an instruction that hands over to `exec` keeps its delay
mut exec_keeps_delay     's/delay <= \(host_exec \| exec_next_valid\) \? 5.d0 : delay_val;/delay <= host_exec ? 5'"'"'d0 : delay_val;/'
# a machine push does not see the host pop of the same cycle
mut rx_full_ignores_pop  's/wire       rx_full_eff  = rx_full_w \& ~host_pop_ok;/wire       rx_full_eff  = rx_full_w;/'
# relative interrupt numbers do not add the machine index
mut irq_rel_ignored      's/lo = idx\[1:0\] \+ SM_ID\[1:0\];/lo = idx[1:0];/'
# a stalled one bit `in` clocks the CRC register
mut crc_on_stalled_in    's/crc_fire = !stall \&\& crc_in \&\& n == 6.d1;/crc_fire = crc_in \&\& n == 6'"'"'d1;/'
# `jmp pin` reads the pins rotated by the input base
mut jmp_pin_rotated      's/3.d6: taken = pins_in\[jmp_pin\];/3'"'"'d6: taken = in_pins[jmp_pin];/'
# a debug flag set in the cycle of its clear survives
mut clear_beats_set      's/f_rxstall <= \(f_rxstall \| \(executing \& set_rxstall\)\) \& ~fdebug_clr\[0\];/f_rxstall <= (f_rxstall \& ~fdebug_clr[0]) | (executing \& set_rxstall);/'
# a non-blocking `pull` on an empty FIFO loads zero instead of the X register
mut pull_noblock_zero    's/else begin osr_w = x; osr_cnt_w = 6.d0; end/else begin osr_w = 32'"'"'d0; osr_cnt_w = 6'"'"'d0; end/'
# the wrap lands one instruction past the wrap target
mut wrap_off_by_one      's/wire \[4:0\] pc_seq  = \(pc == wrap_top\) \? wrap_bottom : pc \+ 5.d1;/wire [4:0] pc_seq  = (pc == wrap_top) ? wrap_bottom + 5'"'"'d1 : pc + 5'"'"'d1;/'
# a `wait` does not apply its side-set
mut sideset_not_on_wait  's/ss_en = side_enable \&\& \(side_cnt != 3.d0\);/ss_en = side_enable \&\& (side_cnt != 3'"'"'d0) \&\& !(opc == 3'"'"'d1);/'
echo "$missed mutant(s) not detected"
exit $missed
