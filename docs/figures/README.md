# The figures

I didn’t want to update every diagram by hand each time a result changed. The scripts pull the numbers from the repo, and CI checks that the figures still match.

`python3 docs/figures/draw.py` draws them, with nothing but Python 3, and `draw.py --check` says whether a committed
figure differs from what the script draws. The numbers are read from these files:

| figure | numbers from |
|---|---|
| `film.svg` | `tools/draw/pictures/lin_header.txt`, the drawing, `data/lin_header.lean` and `data/lin_header.txt`, as for `drawing.svg`, and `data/lin_header_link.lean` and `data/lin_header_link.txt`, the file that `draw link` writes for the two ends of this drawing and what is printed, for the place of the byte in the word of the second chip. The waveforms aren't recorded: they are the drawing with the bits of three bytes in it, as the theorem says, with 2.2 pixels for a clock, so the first character is a bit longer than the others. All of it is there from the first frame on. Its parts play one after the other in twelve seconds, three times, with nothing but CSS, and nothing moves for anybody who has asked their system for less motion |
| `uart_pins.svg` | `data/uart_tx.run`, the levels of the SystemVerilog in the simulator Icarus Verilog. The script compares TX with the statement of `pins_uart_tx` in `lean/Rtl/PinsUart.lean`, clock by clock, and the program that the host loads with `firmware/uart_tx.json`. What the statement says about TX is in `uartTxExpected` in `lean/Corollary/Proofs/Uart.lean`, and which register an address is in [`docs/REGISTERS.md`](../REGISTERS.md) |
| `chip.svg` | `src/tt_um_robertboy18_corollary.sv`, with the flip-flops of the synchronizer, `src/corollary_fifo.sv`, and `info.yaml`, with the GPIOs |
| `proof_chain.svg` | [`docs/RESULTS.md`](../RESULTS.md) for the certificates, [`docs/RTL_PROOF.md`](../RTL_PROOF.md) for the output signals, the files in `src/`, and `data/uart_tx.run` for the small wave, with the clocks of a bit from `lean/Rtl/PinsUart.lean` and `lean/Corollary/Proofs/Uart.lean` |
| `drawing.svg` | `tools/draw/pictures/lin_header.txt`, the drawing, `data/lin_header.lean`, the file that `draw prove` writes for it, and `data/lin_header.txt`, what it and Lean print. The script encodes the program in the Lean file with the tables in `lean/Corollary/ISA.lean`, and the listing has to be the same, word for word. How far apart two frames are at least is what the tool prints, and it has to be the number for two words in `arrivals_apart` in `lean/Wave/Stream.lean` |
| `two_chips.svg` | [`tools/draw/LINK.md`](../../tools/draw/LINK.md) for the picture from Jane Street's test, `tools/draw/hardcaml/wire/txrx_6n1.txt`, the drawing, `data/txrx_6n1_link.lean`, the file that `draw link` writes for it, and `data/txrx_6n1_link.txt`, what it and Lean print. As for `drawing.svg`, the script encodes both programs in the Lean file, and the listings have to be the same |
| `two_clocks.svg` | `tools/draw/links_simulated.tsv`, the table of `tools/draw/simulate_link.py`, for the ranges and the first wrong words, and [`tools/draw/LINK.md`](../../tools/draw/LINK.md) for the bits of each drawing |
| `pio_corpus.svg` | `tools/pio_random/results.tsv` and `files.tsv`, a row for each program and each file, and `compare.py` for the clocks and for what was compared, and `README.md` there for the number of errors in the emulator and for the programs that are accepted with a note, and `theorems.tsv`, a row for each program that is accepted, for the last bar |

To make the two recorded runs again, with Lean and Icarus Verilog:

```
(cd lean && lake build RtlPins Wave draw)
mkdir -p /tmp/run && TMPDIR=/tmp/run tools/rtl/sim/run.sh
python3 tools/rtl/sim/figure.py /tmp/run/tmp.* docs/figures/data/uart_tx.run
cd lean
lake exe draw prove ../tools/draw/pictures/lin_header.txt -o ../docs/figures/data
lake env lean ../docs/figures/data/lin_header.lean
lake exe draw link ../tools/draw/pictures/lin_header.txt -o ../docs/figures/data
lake env lean ../docs/figures/data/lin_header_link.lean
lake exe draw link ../tools/draw/hardcaml/wire/txrx_6n1.txt -o ../docs/figures/data
lake env lean ../docs/figures/data/txrx_6n1_link.lean
```

`data/lin_header.txt` is the `draw prove` command and the one after it with what they print. The first of them also
writes `data/lin_header.json`, the image for the driver, which no figure needs. `data/lin_header_link.txt` and
`data/txrx_6n1_link.txt` are the same for the other two pairs of commands, and the JSON files of these, with both
programs, aren't needed either. `docs/figures/record.sh` does all of this for the three drawings. The `lean` workflow
runs it on each push, and then the files have to be the same as before and `draw.py --check` has to pass.

Each of the three Lean files is about one drawing and the program for it, or the two programs, and says nothing about
any other drawing. `draw` has written them, nobody has changed them, and no library in `lean/` imports them. So
`lake build` doesn't check them, and they don't count in the numbers of theorems in [`docs/RESULTS.md`](../RESULTS.md).
The check is `lake env lean`, and the last line of each `.txt` file is what it says. `data/lin_header_link.lean`, for
example, has eight theorems. Two of them are about the pair of chips, `arrives` with one clock for both and
`arrives_apart` with a clock for each. The other six are steps on the way there: what the drawing says, and that each of
the two programs is loaded and does its part.
