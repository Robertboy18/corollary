# PIO sources and pioasm output

Eleven programs came from the RP2040’s programmable I/O (PIO) ecosystem. I’ve kept the sources and the output of the PIO assembler, `pioasm`, here so you can check the proofs that the instruction words match.

The `.pio` files in `pico-examples/` and `Pico-PIO-USB/` are copies of upstream files, byte for byte. `tools/ports.py`
(`SOURCES`) records the git blob id of each and `test/test_pio2corollary.py` checks it.

| file | upstream | commit | path |
|---|---|---|---|
| `pico-examples/uart_tx.pio` | github.com/raspberrypi/pico-examples | 0d62f75b | `pio/uart_tx/uart_tx.pio` |
| `pico-examples/uart_rx.pio` | | 0d62f75b | `pio/uart_rx/uart_rx.pio` |
| `pico-examples/spi.pio` | | 0d62f75b | `pio/spi/spi.pio` |
| `pico-examples/i2c.pio` | | 0d62f75b | `pio/i2c/i2c.pio` |
| `pico-examples/manchester_encoding.pio` | | 0d62f75b | `pio/manchester_encoding/manchester_encoding.pio` |
| `pico-examples/nec_receive.pio` | | 0d62f75b | `pio/ir_nec/nec_receive_library/nec_receive.pio` |
| `pico-examples/ws2812.pio` | | eca13acf (tag sdk-1.5.1) | `pio/ws2812/ws2812.pio` |
| `Pico-PIO-USB/usb_rx.pio` | github.com/sekigon-gonnoc/Pico-PIO-USB | b186e36b (tag 0.7.3) | `src/usb_rx.pio` |
| `Pico-PIO-USB/usb_tx.pio` | | b186e36b (tag 0.7.3) | `src/usb_tx.pio` |

`ws2812.pio` is the revision before pico-examples commit 51982de (2024-05-02), which changed the timing constants T1,
T2, T3 from 2, 5, 3 to 3, 3, 4. Corollary ships the earlier timing. The current upstream file differs from Corollary's
`ws2812` in the delay of three instructions. `manchester_encoding.pio` isn't shipped as firmware. It is the worked
example of `tools/examples/`. `nec_receive.pio` is the source of the `nec_rx` firmware, word for word. Its row is in
`tools/ports.py`.

The files from pico-examples are Copyright (c) 2020 Raspberry Pi (Trading) Ltd., except for `nec_receive.pio`, which is
Copyright (c) 2021 mjcross. All of them are under BSD-3-Clause. The two files from Pico-PIO-USB are Copyright (c)
2021-2024 sekigon-gonnoc, MIT. [`THIRD_PARTY_NOTICES.md`](../../THIRD_PARTY_NOTICES.md) has the copyright line of each
file and both license texts.

`corollary/crc_stream.pio` is Corollary's own `crc_stream` in pioasm syntax. `isa.pio` (1,499 instructions that pioasm
accepts for PIO version 0: every operand value at delay and side-set 0, every jump condition to every address, every
delay and side-set value on `nop`) is written by `python3 tools/ports.py pioasm`.

`pioasm/*.json` is what `pioasm -o json` prints for each of these files: pioasm 2.3.1, built from
github.com/raspberrypi/pico-sdk at 079c6f39 by `tools/build_pioasm.sh`. The C blocks of the upstream files appear in
that output under the same licenses.
