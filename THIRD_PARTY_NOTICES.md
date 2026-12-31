# Third party notices

Corollary is released under the Apache License 2.0 (`LICENSE`). Five parts of it come from other
projects and keep their own licences.

## pico-examples

The UART transmitter and receiver, the SPI controller (both clock phases), the I2C master
`i2c` with its START and STOP table, the WS2812 driver and the NEC infrared receiver in
`lean/Corollary/Programs/` are the PIO programs of https://github.com/raspberrypi/pico-examples,
written in Corollary's assembler syntax; `i2c_fast` is derived from the I2C master. Their images are
in `firmware/`. The WS2812 driver is the pico-examples `ws2812` program at tag sdk-1.5.1. Unchanged
copies of the upstream `.pio` files, and pioasm's output for them (which includes their C blocks),
are in `tools/pio/`; `tools/pio/README.md` lists the upstream commit and path of each. The images in
`tools/examples/` are converted from `manchester_encoding.pio`.

Each of the upstream files names its copyright holder and says `SPDX-License-Identifier: BSD-3-Clause`:

| file in `tools/pio/pico-examples/` | copyright line in the file | what comes from it |
|---|---|---|
| `uart_tx.pio` | Copyright (c) 2020 Raspberry Pi (Trading) Ltd. | `uart_tx` |
| `uart_rx.pio` | Copyright (c) 2020 Raspberry Pi (Trading) Ltd. | `uart_rx` |
| `spi.pio` | Copyright (c) 2020 Raspberry Pi (Trading) Ltd. | `spi_cpha0`, `spi_cpha1` |
| `i2c.pio` | Copyright (c) 2020 Raspberry Pi (Trading) Ltd. | `i2c`, `set_scl_sda`, and `i2c_fast`, which is derived from `i2c` |
| `ws2812.pio` | Copyright (c) 2020 Raspberry Pi (Trading) Ltd. | `ws2812` |
| `nec_receive.pio` | Copyright (c) 2021 mjcross | `nec_rx` |
| `manchester_encoding.pio` | Copyright (c) 2020 Raspberry Pi (Trading) Ltd. | `manchester_tx.json` and `manchester_rx.json` in `tools/examples/` |

`tools/pio_random/official.json` has the instruction words of all programs in the `.pio` files of
pico-examples (at commit 0d62f75b) and of Pico-PIO-USB (at tag 0.7.3). With this list our sample of
programs from GitHub leaves out copies of them. Besides the seven files above, these ones of
pico-examples are in it, and they say `SPDX-License-Identifier: BSD-3-Clause` too:

| files in pico-examples | copyright line in each of them |
|---|---|
| `dma/channel_irq/pio_serialiser.pio`, `pio/addition/addition.pio`, `pio/apa102/apa102.pio`, `pio/differential_manchester/differential_manchester.pio`, `pio/hello_pio/hello.pio`, `pio/hub75/hub75.pio`, `pio/pio_blink/blink.pio`, `pio/pwm/pwm.pio`, `pio/squarewave/squarewave.pio`, `pio/squarewave/squarewave_fast.pio`, `pio/squarewave/squarewave_wrap.pio`, `pio/st7789_lcd/st7789_lcd.pio` | Copyright (c) 2020 Raspberry Pi (Trading) Ltd. |
| `adc/dma_capture/resistor_dac.pio`, `pio/clocked_input/clocked_input.pio` | Copyright (c) 2021 Raspberry Pi (Trading) Ltd. |
| `pio/quadrature_encoder/quadrature_encoder.pio`, `pio/quadrature_encoder_substep/quadrature_encoder_substep.pio` | Copyright (c) 2023 Raspberry Pi (Trading) Ltd. |
| `pio/ir_nec/nec_transmit_library/nec_carrier_burst.pio`, `pio/ir_nec/nec_transmit_library/nec_carrier_control.pio` | Copyright (c) 2021 mjcross |
| `pio/onewire/onewire_library/onewire_library.pio` | Copyright (c) 2023 mjcross |

All of these are under this licence, which is the `LICENSE.TXT` of pico-examples. For the files of
mjcross, and so for `nec_rx`, the copyright notice is the one of mjcross.

```
Copyright 2020 (c) 2020 Raspberry Pi (Trading) Ltd.

Redistribution and use in source and binary forms, with or without modification, are permitted provided that the
following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this list of conditions and the following
   disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following
   disclaimer in the documentation and/or other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its contributors may be used to endorse or promote products
   derived from this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES,
INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY,
WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF
THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```

## Pico-PIO-USB

The USB receiver programs `usb_edge` and `usb_nrzi` in `lean/Corollary/Programs/Usb.lean` are
transcribed from `usb_rx.pio` of https://github.com/sekigon-gonnoc/Pico-PIO-USB, and the
transmitter `usb_tx` has the words of `usb_tx_dmdp` in its `usb_tx.pio`. Their images are in
`firmware/`. Unchanged copies of `usb_rx.pio` and `usb_tx.pio` (tag 0.7.3), and pioasm's output for
them, are in `tools/pio/`. The two files have a copyright line of their own, with more years than the
project's licence:

| file in `tools/pio/Pico-PIO-USB/` | copyright line in the file | what comes from it |
|---|---|---|
| `usb_rx.pio` | Copyright (c) 2021-2024 sekigon-gonnoc | `usb_edge`, `usb_nrzi` |
| `usb_tx.pio` | Copyright (c) 2021-2024 sekigon-gonnoc | `usb_tx` |

The words of all programs in these two files are in `tools/pio_random/official.json` as well.

All of these are under this licence, which is the `LICENSE` of Pico-PIO-USB:

```
MIT License

Copyright (c) 2021 sekigon-gonnoc

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## hardcaml_hobby_boards_kernel

The drawings in `tools/draw/hardcaml/` are made from the waveforms that are printed in `test/test_uart.ml` of
https://github.com/janestreet/hardcaml_hobby_boards_kernel, at commit
501b826f953fa1c2db6447d23b48d3f6af3cf7c6, by `drawings.py` in that directory. The pages
`tools/draw/hardcaml/README.md` and `tools/draw/LINK.md` quote two of the waveforms, and
`docs/figures/two_chips.svg` shows one of them. The drawing for that figure is also in
`docs/figures/data/txrx_6n1_link.txt` and `docs/figures/data/txrx_6n1_link.lean`. All of these are under
this licence:

```
The MIT License

Copyright (c) 2025--2026 Jane Street Group, LLC <opensource-contacts@janestreet.com>

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## AnTT

`tools/antt/translator.patch` changes the Mathlib tools of https://github.com/anthropics/rattle
(`antt/mathlib/tools`, commit 3237c149) and quotes lines of them, and `tools/antt/run.sh` follows the
steps of the script there. They are under the Apache License 2.0, with the text that is in `LICENSE`.
The `NOTICE` file of that repository begins:

```
Rattle
Copyright 2026 Anthropic PBC

This product includes software developed at Anthropic PBC.
```

Two of the patched files are ported from Lean 4, which has the same licence, and they have the headers
of the files that they come from:

| patched file | copyright line in the file | author |
|---|---|---|
| `translate/src/kernel.rs` | Copyright (c) 2013-14 Microsoft Corporation. All rights reserved. | Leonardo de Moura |
| | Copyright (c) 2018 Microsoft Corporation. All rights reserved. (twice) | Leonardo de Moura |
| | Copyright (c) 2015 Microsoft Corporation. All rights reserved. | Leonardo de Moura |
| `translate/base/TrOv.lean` | Copyright (c) 2020 Microsoft Corporation. All rights reserved. | Leonardo de Moura, Mario Carneiro |
| | Copyright (c) 2016 Microsoft Corporation. All rights reserved. | Leonardo de Moura |
| | Copyright (c) 2019 Microsoft Corporation. All rights reserved. | Leonardo de Moura |

Both files also say "Modified by Anthropic, 2026-12-13", and our patch changes them again. The other patched
files say "Copyright 2026 Anthropic PBC", except for `translate/base/NAMES.tsv`, which has no header.
Upstream's `antt/mathlib/NOTICE.md` says whose work some of the patched files follow, all of it under the
Apache License 2.0 too. `kernel.rs` follows Lean's kernel, lean4lean by Mario Carneiro and, in how it compares
universe levels, nanoda by Chris Bailey. `env.rs` and `term.rs` follow Lean's kernel in the rules for universe
levels. The term store has the design of nanoda, and the dump that of lean4export. The files in
`translate/base/` restate definitions or statements of Lean's core, Mathlib or Batteries, with changes.

## Tiny Tapeout's project template

`info.yaml`, `.gitignore`, `src/config.json`, `test/Makefile`, `test/requirements.txt`, `test/tb.v`, the headings of
`docs/info.md` and the workflows `docs.yaml`, `gds.yaml` and `test.yaml` in `.github/workflows/` started as files of
https://github.com/TinyTapeout/ttihp-verilog-template, which is under the Apache License 2.0 too, with the text that is
in `LICENSE`. None of these files has a copyright line in the template. Its test has one ("© 2024 Tiny Tapeout"), and
`test/test.py` here is another test, with the same few lines for the clock and the reset.

## Not part of this repository

Some scripts fetch files of other projects when they run, and none of these files are here. `tools/netlist/pdk.sh`
gets three files of IHP's open PDK (https://github.com/IHP-GmbH/IHP-Open-PDK, Apache License 2.0),
`tools/draw/decode/library.sh` gets sigrok's libsigrokdecode (GPL, version 3 or later), and
`tools/pio_random/fetch.py` gets the PIO programs of the sample from GitHub, which have many licences.
