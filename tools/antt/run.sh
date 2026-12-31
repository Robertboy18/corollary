#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# The steps of a run follow run.sh of AnTT's Mathlib tools, Copyright 2026 Anthropic PBC.

# Recheck the Lean theorems with AnTT’s own kernels. See docs/ANTT.md for results.
#   ANTT=CHECKOUT/antt tools/antt/run.sh WORK [GROUP...]
# CHECKOUT is a checkout of github.com/anthropics/rattle, built. antt and antt-core come from
# CHECKOUT/antt/target/release or from PATH. lean/ has to be built too:
#   lake build Corollary corollary KernelProofs Rtl RtlPins Wave Pio draw
# WORK is a folder for everything that this writes, up to 2 GB for a group. The groups are in
# groups.tsv, and without a name all of them run except quick. After that, tools/antt/report.py WORK
# prints what became of each theorem.
# JOBS (4): threads. TASK_MEMORY (8GiB), STEPS (2000000000): the most that one task of AnTT may take.
set -euo pipefail
[ $# -ge 1 ] || { sed -n '/^# Rechecks/,/^# JOBS/s/^# //p' "$0" >&2; exit 2; }
wrong() { echo "$*" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); lean_dir=$(cd "$here/../../lean" && pwd)
[ -d "${ANTT:-}/lib" ] || wrong "ANTT must name the folder antt/ of an AnTT checkout"
antt=$(cd "$ANTT" && pwd); PATH=$antt/target/release:$PATH
for x in antt antt-core lean cargo python3; do command -v $x > /dev/null || wrong "$x is not on PATH"; done
mkdir -p "$1"; work=$(cd "$1" && pwd); shift
export JOBS=${JOBS:-4} TASK_MEMORY=${TASK_MEMORY:-8GiB} STEPS=${STEPS:-2000000000} TR_THREADS=${JOBS:-4}
LEAN_SYSROOT=$(cd "$lean_dir" && lean --print-prefix); lean=$LEAN_SYSROOT/bin/lean
export LEAN_SYSROOT LEAN_PATH=$work/bin:$lean_dir/.lake/build/lib/lean LEAN_STACK_SIZE_KB=2000000
[[ $("$lean" --version) == *"version 4.35.0,"* ]] || wrong "this needs Lean 4.35.0, and lean/ has: $("$lean" --version)"
ulimit -s hard

# Only once: compile the tools of the AnTT release with our patch, and list the theorems.
if [ ! -e "$work/ready" ]; then
  rm -rf "$work/tools" "$work/bin"; mkdir -p "$work/bin"
  cp -rL "$antt/mathlib/tools" "$work/tools"
  patch --quiet -d "$work/tools" -p2 < "$here/translator.patch"
  (cd "$work/tools/translate/lean" && "$lean" -c "$work/bin/Dump.c" Dump.lean && "${lean}c" -O2 -o "$work/bin/dump" "$work/bin/Dump.c" dump.c)
  (cd "$work/tools/translate/base" && "$lean" -o "$work/bin/TrOv.olean" TrOv.lean)
  cargo build --release --offline --quiet --manifest-path "$work/tools/translate/Cargo.toml" --target-dir "$work/target"
  "$work/bin/dump" "$work/overrides.dump" -a TrOv > /dev/null
  "$lean" --run "$here/theorems.lean" "$work/theorems.tsv" Corollary.Axioms KernelProofs RtlPins Wave Pio
  "$lean" --run "$here/theorems.lean" "$work/theorems-draw.tsv" Draw
  grep '^Draw' "$work/theorems-draw.tsv" >> "$work/theorems.tsv"
  touch "$work/ready"
fi

all=$(grep -v '^#' "$here/groups.tsv" | cut -f1 | grep -vx quick); status=0
for group in ${*:-$all}; do
  row=$(grep -P "^$group\t" "$here/groups.tsv") || wrong "no such group: $group"
  run=$work/runs/$group; rm -rf "$run"; mkdir -p "$run/out"
  echo "== $group"
  imports=$(python3 "$here/report.py" --roots "$work/theorems.tsv" "$run/roots.txt" $(cut -f2 <<< "$row"))
  other=$(cut -f3 <<< "$row")
  [ -z "$other" ] || [ -e "$work/bin/$other.olean" ] || "$lean" -R "$here" -o "$work/bin/$other.olean" "$here/$other.lean"
  "$work/bin/dump" "$run/lean.dump" $(printf -- '-i %s ' $imports) ${other:+-s "$other"} -f "$run/roots.txt" > "$run/log"
  # TR_DEFER: evaluations of more than this many steps are left to AnTT's kernels.
  # TR_GIVEN: the axioms of bv_decide become axioms in AnTT.
  # TR_SHUT: definitions that count as irreducible, so they aren't unfolded. In the Lean sources that
  # is a local attribute.
  TR_OV=$work/overrides.dump TR_DEFER=300000 TR_GIVEN=bv_decide TR_SHUT=$(cut -f4 <<< "$row") \
    "$work/target/release/tr" run "$run/lean.dump" "$run/out" "$work/tools/translate/base" >> "$run/log" 2>&1
  python3 "$work/tools/check.py" "$run" "$antt" 2>&1 | tee -a "$run/log" | grep -E '^(PASSED|FAILED)' || status=1
done
exit $status
