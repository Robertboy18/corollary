#!/bin/bash
# Refresh docs/figures/data with draw and Lean. Run `lake build Wave draw` in lean/ first.
set -eu
cd "$(dirname "$0")/../../lean"
data=../docs/figures/data
record() {   # record <name of the files> <prove or link> <drawing>
  local draw="lake exe draw $2 $3 -o $data" check="lake env lean $data/$1.lean" new=$data/$1.txt.new
  { echo "\$ $draw" && $draw && echo && echo "\$ $check" && $check; } > "$new" || { cat "$new"; rm "$new"; exit 1; }
  mv "$new" "$data/$1.txt"
  rm "$data/$1.json"      # the image for the driver, which no figure needs
}
record lin_header prove ../tools/draw/pictures/lin_header.txt
record lin_header_link link ../tools/draw/pictures/lin_header.txt
record txrx_6n1_link link ../tools/draw/hardcaml/wire/txrx_6n1.txt
