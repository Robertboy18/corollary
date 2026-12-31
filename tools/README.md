# Tools

Have a `.pio` file? Start with `pio2corollary.py` below. If you already know what the signal looks like, try [drawing it](draw/README.md). The rest of the tools help check the result.

Corollary keeps the instruction encoding of the PIO, the programmable I/O of the RP2040 (the chip on a Raspberry Pi
Pico). So a program written for `pioasm`, the assembler of the Raspberry Pi pico-sdk, runs from the same instruction
words.

| file | what it is |
|---|---|
| `pio2corollary.py` | turns a `.pio` program into a firmware JSON that `host/corollary_host.py` loads |
| `build_pioasm.sh` | builds pioasm 2.3.1 from the pinned pico-sdk commit into `tools/build/` |
| `ports.py` | the table of the eleven shipped programs that are ports, and the generators of the comparison |
| `pio/` | the upstream `.pio` sources, unchanged, and what pioasm prints for them ([`pio/README.md`](pio/README.md)) |
| `examples/` | a worked import: the Manchester transmitter and receiver of pico-examples |
| `antt/` | the scripts, the translator patch and the other proofs with which AnTT, another proof assistant, rechecks the theorems of `lean/`, and what became of each ([`docs/ANTT.md`](../docs/ANTT.md)) |
| `pio_random/` | 1,480 PIO programs from other people's repositories: which ones `pio2corollary.py` accepts, 688 of them run on the Verilog next to an RP2040 emulator, and a theorem for each of 1,396 ([`pio_random/README.md`](pio_random/README.md)) |
| `pio_spec/` | the PIO block of `lean/Pio/Spec.lean` next to an RP2040 emulator ([`pio_spec/README.md`](pio_spec/README.md)) |
| `rtl/` | the translation of `src/` to Lean for the proofs in `lean/Rtl/`, and its check ([`docs/RTL_PROOF.md`](../docs/RTL_PROOF.md)) |
| `netlist/` | the netlist of the layout: the comparison with the Verilog, the scenarios with its delays, and random planted faults ([`netlist/README.md`](netlist/README.md)) |
| `draw/` | drawings of waveforms: a program and a theorem for each ([`draw/README.md`](draw/README.md)), also from Jane Street's tests ([`draw/hardcaml/README.md`](draw/hardcaml/README.md)), from diagrams in WaveDrom ([`draw/wavedrom/README.md`](draw/wavedrom/README.md)) and for two chips ([`draw/LINK.md`](draw/LINK.md)); and recordings of a logic analyzer, played by the chip ([`draw/replay/README.md`](draw/replay/README.md)) |

## Import a .pio program

1. Get pioasm, once: `tools/build_pioasm.sh` needs git, cmake and a C++ compiler, and a few seconds. Any pioasm of
   pico-sdk 2.3.0 or later works: put it on `PATH` or name it in `$PIOASM`.

2. Ask whether Corollary has everything the program uses:

   ```
   $ tools/pio2corollary.py --check tools/pio/pico-examples/manchester_encoding.pio
   manchester_tx (6 words): ok
   manchester_rx (6 words): ok
   ```

3. Convert. A `.pio` file holds the instructions. Which pins they use, the shift directions and what runs before the
   start are set up by the C function in its `% c-sdk` block. Restate that function as options:

   | pico-sdk call | option |
   |---|---|
   | `sm_config_set_out_pins(&c, base, n)` | `--out-pins BASE N` |
   | `sm_config_set_set_pins(&c, base, n)` | `--set-pins BASE N` (as on a Pico, `set pins` writes no pin without it) |
   | `sm_config_set_sideset_pins(&c, base)` | `--sideset-pins BASE` |
   | `sm_config_set_in_pins(&c, base)` | `--in-pins BASE` |
   | `sm_config_set_jmp_pin(&c, pin)` | `--jmp-pin PIN` |
   | `sm_config_set_out_shift(&c, right, autopull, n)` | `--out-shift left\|right auto\|manual N` |
   | `sm_config_set_in_shift(&c, right, autopush, n)` | `--in-shift left\|right auto\|manual N` |
   | `sm_config_set_clkdiv(&c, div)` | `--clkdiv N`, an integer (`Corollary.set_clkdiv` changes it later) |
   | `sm_config_set_mov_status(&c, type, n)` | `--mov-status tx\|rx N` |
   | `pio_sm_init(pio, sm, offset + label, &c)` | `--entry LABEL` (default: the first instruction) |
   | `pio_sm_set_pins...`, `pio_sm_set_consecutive_pindirs`, `pio_sm_exec` | `--init "set pins, 0"`, one per instruction, in order; `--init-set-pins BASE N` if those pins aren't the program's SET pins |
   | `gpio_set_oeover`, `gpio_set_outover`, `gpio_set_inover` with `GPIO_OVERRIDE_INVERT` | `--oe-inv PINS`, `--out-inv PINS`, `--in-inv PINS` |
   | `sm_config_set_fifo_join` | none: the FIFOs hold four words each way |
   | `pio_gpio_init`, pull-ups | none: the pins are wired; pull-ups are on the board |

   `.side_set`, `.wrap`, `.in`, `.out`, `.set`, `.mov_status` and `.clock_div` in the source are read from pioasm and
   need no option. Pins are Corollary GPIO numbers: 0..7 are `uio[0..7]` (both directions), 8..14 are `uo_out[1..7]`
   (outputs), 15..19 are `ui_in[3..7]` (inputs). `--pin NAME=GPIO` names a pin for use in the other options. The clock
   is the chip's 25 MHz clock divided by an integer: a program that takes `c` execution cycles per bit runs at
   `25 MHz / (c * clkdiv)`.

   ```
   $ tools/pio2corollary.py tools/pio/pico-examples/manchester_encoding.pio -p manchester_tx \
       --pin tx=0 --sideset-pins tx --set-pins tx 1 --out-shift right auto 32 \
       --init "set pins, 0" --init "set pindirs, 1" --entry start -o manchester_tx.json
   $ tools/pio2corollary.py tools/pio/pico-examples/manchester_encoding.pio -p manchester_rx \
       --pin rx=1 --in-pins rx --jmp-pin rx --set-pins rx 1 --in-shift right auto 32 \
       --init "set pindirs, 0" --init "set x, 1" --init "set y, 0" --init "wait 1 pin 0" \
       -o manchester_rx.json
   ```

   These are the two commands of `tools/examples/manchester.sh`, and the JSON files they write are in `tools/examples/`.
   Each holds the words, the five configuration registers, the init instructions, the entry address and a listing:

   ```
   00 b542  do_1:       nop side 0 [5]
   01 1b04              jmp start side 1 [3]
   02 bd42  do_0:       nop side 1 [5]
   03 b342              nop side 0 [3]
   04 6021  start:      out x, 1
   05 0022              jmp !x do_0
   ```

4. Load and run, on the demo board or in simulation, with `host/corollary_host.py`. With a wire from `uio[0]` to
   `uio[1]`:

   ```python
   tx = Corollary.firmware("manchester_tx.json")
   rx = Corollary.firmware("manchester_rx.json")
   corollary.load(0, tx)            # machine 0, program memory 0..5
   corollary.load(1, rx, origin=6)  # machine 1, program memory 6..11
   for word in (0, 0x0FF0A55A, 0x12345678):
       corollary.put(0, word)
   corollary.enable(0b11)
   print([hex(corollary.get(1)) for _ in range(3)])  # ['0x0', '0xff0a55a', '0x12345678']
   ```

   `tools/examples/test_manchester.py` does exactly this on the Verilog, in simulation, through the SPI port:

   ```
   cd test && PYTHONPATH=../tools/examples make COCOTB_TEST_MODULES=test_manchester
   ```

   Neither program is shipped with Corollary, and neither was changed: one bit takes 12 clocks at divider 1, 2.08
   Mbit/s.

## Limits

`pio2corollary.py` refuses a program, and says why, when it uses something the chip doesn't have:

* RP2350 (PIO version 1) instructions and modes: `mov pindirs`, `wait jmppin`, `irq prev` and `irq next`,
  `mov rxfifo[]`, `mov osr, rxfifo[]`, `wait gpio` above 31, `.fifo txput`, `txget` and `putget`, `.mov_status irq`, an
  `.in` pin count below 32;
* encodings the RP2040 reserves, among them `in status`, which pioasm accepts;
* a fractional clock divider, a status level above 7, a nonzero `.origin`.

It converts with a note: `.fifo tx` and `.fifo rx` (no FIFO joining), and a pin group, jump pin or `wait` that reaches
GPIO 20..31 (they don't exist: they read zero and ignore writes).

It doesn't check behavior. The words are the PIO's, but the machine isn't an RP2040. The divider is an integer, and
autopull and autopush differ in corner cases. There are 20 pins, FIFOs of four words and one program memory of 32 words
for the three machines. And the host sits behind an SPI port, so a program that needs the processor to answer within a
few bit times won't work as it does on a Pico. [`docs/ISA.md`](../docs/ISA.md#compatibility-with-the-rp2040-pio),
"Compatibility with the RP2040 PIO", has the list. Of the 44 programs in pico-examples and Pico-PIO-USB (at the commits
in [`pio/README.md`](pio/README.md)) all 44 pass `--check`. That is a statement about encodings and directives, and only
the eleven shipped ports and the two Manchester programs have been run. Of 1,480 programs from other repositories, 1,415
pass it, eight of them with the note on joined FIFOs and 81 with the one on pins. 688 of those have been run next to an
RP2040 emulator, with autopull and autopush off, and [`pio_random/README.md`](pio_random/README.md) says what that
shows.

Corollary's CRC unit isn't part of the PIO. Its configuration can be added to any program (`--crc-poly`, `--crc-in`,
`--crc-out`, `--crc-right`), and `tools/pio/corollary/crc_stream.pio` is the shipped `crc_stream` written this way. The
two instructions that read and write the CRC register have no pioasm mnemonic and can only be written as `.word`, for
example `.word (0xa06b)` for `mov crc, !null` (see `pio2corollary.py`). Programs that need them, or the Lean proofs, are
better written in Lean (`lean/Corollary/Programs/`).

## The comparison with pioasm

`lean/Corollary/Proofs/Pioasm.lean` proves that Corollary's assembler gives each of 1,499 instructions that pioasm
accepts for PIO version 0, the RP2040's, the word pioasm gives it. Lean's kernel, the part of Lean that checks proofs,
evaluates both sides. (That is the theorem `isa`. The operands are covered in full, and so is the field for delay and
side-set, but not every combination of the two. The text at the top of the module states the scope.) It also proves that
each of the eleven ported programs assembles to pioasm's words, wrap bounds and side-set directive. The numbers in those
theorems are generated from `tools/pio/pioasm/*.json`:

```
tools/build_pioasm.sh             # pioasm 2.3.1, pico-sdk 079c6f39
python3 tools/ports.py pioasm     # reassemble tools/pio, rewrite tools/pio/pioasm/*.json
python3 tools/ports.py lean       # rewrite the tables in lean/Corollary/Proofs/Pioasm.lean
python3 tools/ports.py table      # program, pioasm words, Corollary words
cd test && python3 -m unittest -v test_pio2corollary
```

`test/test_pio2corollary.py` needs no simulator and no pioasm. With pioasm installed it also checks that pioasm still
prints the stored output.
