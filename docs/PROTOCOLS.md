# Protocols

Want to know which pin to connect, how fast you can run it or what the proof covers? Look up the program below. UART, SPI and I2C all run on the same hardware.

The number after each program is its size in words. All three machines share 32 words. At 25 MHz, divider `n` gives you one execution cycle every `n` clocks. See [the proof assumptions](VERIFICATION.md) for the cases covered in the model and [the RTL table](RTL_PROOF.md) for each program’s proofs from reset through the SPI pins.

| protocol | programs | roles, rates and limits | theorems on the Lean model |
|---|---|---|---|
| UART 8N1 | `uart_tx` 4, `uart_rx` 9 | any rate from the divider; 115,200 baud is within 0.5 % at 25 MHz. Receive buffers five bytes without the host | transmit: any nonempty list of bytes as back to back frames at every divider from 1 to 65,535, for a host that keeps the FIFO, the queue between host and machine, fed (kernel proof). Receive at divider 3: every byte at the nominal rate and one clock per bit fast or slow; a bad stop bit is flagged; transmitter and receiver at once. At divider 1, as shipped: every byte at the nominal rate, and any number of bytes one after the other or with pauses of any length, whatever the line does in 67 of the 80 clocks of each (`uart_rx_stream`, on the netlists of the Verilog) |
| SPI | `spi_cpha0` 2, `spi_cpha1` 3, `spi_target` 20 | controller in modes 0 to 3, up to 3.125 MHz at 25 MHz, chip select driven by the host; target in mode 0, whole bytes | MOSI on the sampling edges of each mode at dividers 1 and 2, loopback at divider 2 (at divider 1, as shipped, it fails for some bytes); a controller and a target on one chip exchange bytes |
| I2C | `i2c` 18 with the `set_scl_sda` table 4 | controller, the pico-examples program: 97.7 kHz standard mode, 260.4 kHz fast mode | every byte written and read against a target model; SCL low and high times at dividers 2, 3 and 8; all bus times at dividers 3 and 8 |
| I2C fast mode | `i2c_fast` 18, same table | controller on the I2C Pmod pins: 390.6 kHz with every bus time inside fast mode, 97.7 kHz inside standard mode | every byte written and read; SCL low 1.44 µs, high 1.12 µs, START hold, START setup and STOP setup 0.8 µs, bus free 1.92 µs, data setup 0.64 µs at divider 2 |
| I2C sniffer | `i2c_sniff` 13 | passive: one word per byte with its acknowledge bit, markers for STOP and repeated START. Drives no pin | writes, reads and a repeated START of `i2c_fast` on the same chip are reported, and the transfer is unchanged |
| edge timer | `edges` 10 | one word per level change of one pin: the level and how long it lasted, in steps of two execution cycles | 4,096 waveforms: every edge reported with its level, 5 or 6 clocks after it happened, with no accumulated error |
| NEC infrared | `nec_rx` 9 | receiver, the pico-examples program; divider 1,339 at 25 MHz | at divider 4: every command byte (with the address derived from it) decoded at the nominal burst period and at periods 4.8 % shorter and 9.5 % longer; the same at divider 1,339 in real time, 14,062 clocks per burst period |
| PS/2 | `ps2_rx` 3 | host side receiver | data, odd parity and framing bits of every frame |
| JTAG | `jtag` 2 | drives a TAP controller, the state machine of a JTAG port | every TDI byte with TMS fixed to 0x0F; every TMS byte with TDI fixed to zero, both at dividers 1 and 2; TDO loopback at divider 2 (at divider 1, as shipped, it fails for some bytes) |
| WS2812 | `ws2812` 4 | 800 kHz at 24 MHz, divider 3; 833.3 kHz at 25 MHz | pulse widths for every green byte with red and blue zero; a finite idle tail, not the complete reset interval |
| CAN 2.0A | `can_tx` 8 | scheduled transmitter with an ACK sample, 1 Mbit/s at 25 MHz; see the limits below | the stuffed frame bit for bit for identifier 0x123 and every payload byte, ACK slot sampled; the host encoder round trips every identifier |
| SWD | `swd` 31 | host | debug port (DP) address-8 writes and address-0 reads for 256 selected data words, with wire and parity checks; separately, all 16 request-field combinations at fixed data |
| USB low speed | `usb_tx` 5, `usb_edge` 17, `usb_nrzi` 10 | 1.5 Mbit/s at 24 MHz, all three machines; see the limits below | DATA0 payloads `[b, 0x5A]` transmit and loop back; reception at five discrete sender bit periods from 15.5 to 16.5 clocks, at one launch phase |
| CRC | `crc_stream` 1, and inside `i2c` and `uart_rx` | any CRC up to 32 bits, either bit order | the catalog check values of seven CRCs; agreement with the USB and CAN reference functions for every pair of bytes; the unchanged I2C program computes the SMBus PEC (its checksum) and the UART receiver the Modbus RTU CRC |

A loopback is a run in which the chip reads what it sends itself, and a target model is the device at the other end,
written in Lean.

## Limits

The table is too narrow for these:

* **CAN** is a scheduled transmitter, not a CAN controller. The host encodes the frame (CRC-15 and bit stuffing,
  `canWords` in `lean/Corollary/Programs/Can.lean`), the machine sends it at the bit rate and samples the bus once, in
  the ACK slot. It doesn't wait for an idle bus, doesn't watch the bus during arbitration (when several nodes start at
  once, the one with the lowest identifier goes on), doesn't detect bit, stuff or form errors, doesn't retransmit and
  doesn't receive frames. So it's right for a bus where Corollary is the only transmitter at that time. A frame with up
  to four data bytes fits the FIFO before the start. Longer ones need the host to push a fifth word while the frame is
  on the wire ([`docs/DESIGN.md`](DESIGN.md#throughput-of-the-host-link), "Throughput of the host link").
* **USB receive** is done on the chip: `usb_edge` recovers the bit clock from the transitions and `usb_nrzi` decodes
  NRZI (USB's line code, in which a change of level is a 0) and drops the stuffed bits (Pico-PIO-USB's two programs,
  unchanged). **USB transmit** is encoded by the host: `host/corollary_host.py` computes the CRC, the bit stuffing and
  the NRZI levels and queues the whole packet, which is at most 62 bits on the wire. That covers handshakes, tokens and
  DATA packets with up to 3 payload bytes, not the 8 byte data stage of a control transfer. `usb_tx` takes jump targets
  from its data (`out pc`), so it runs only at program address 0. Its image says `"relocatable": false` and the loader
  refuses any other origin. Nothing behind the SPI port can answer a token within the bus turnaround time, so this is a
  signaling layer, not a USB device.
* **I2C at 400 kHz.** The pico-examples program at divider 2 (390.6 kHz) holds SCL low for 1.2 µs, under the 1.3 µs fast
  mode asks for, so its fast mode setting is divider 3, 260.4 kHz. `i2c_fast` moves delay from the high phase to the low
  phase (18 low and 14 high execution cycles per period) and meets fast mode at 390.6 kHz. To meet standard mode at
  97.7 kHz when the FIFO is filled ahead of the program, either program needs each level of START and STOP held for two
  table entries. (It's 3.2 µs otherwise, against 4.0 and 4.7 µs.) Through the host port that can't happen, because the
  driver queues one entry per level, each behind three SPI transactions. With the port at its fastest, START hold and
  STOP setup measure 976 clocks on the Verilog, 39 µs at 25 MHz, and the bus free time 143 µs. The target model doesn't
  stretch the clock, and rise times aren't modeled.

## More than one at a time

The machines run independently. Programs that run at the same time must fit the shared memory of 32 words and agree on
who owns which pin, on the chip-wide inversion settings and on the clock. USB uses all three machines and all 32 words.
`Firmware.at` and the `origin` argument of the host library place a program above another. Does it still do the same
there? `tick_moved` (`lean/Corollary/Proofs/Relocate.lean`) proves for all programs that an execution cycle of a moved
program is that of the original one, unless the instruction loads the program counter from data or is a `jmp` that
arrived as data.

## Pins

Tiny Tapeout gives a design eight inputs (`ui_in`), eight outputs (`uo_out`) and eight pins that can be both (`uio`).
Four of them are the host's SPI port, and the other 20 are the GPIOs of the programs:

| pad | use |
|---|---|
| `ui_in[0..2]` | host SPI SCK, MOSI, CS_n |
| `uo_out[0]` | host SPI MISO |
| `uio[0..7]` | GPIO 0..7, bidirectional |
| `uo_out[1..7]` | GPIO 8..14, output only |
| `ui_in[3..7]` | GPIO 15..19, input only |

Which pin a program uses is configuration. The shipped images use these defaults, which follow the Tiny Tapeout Pmod
pinouts ([tinytapeout.com/specs/pinouts](https://tinytapeout.com/specs/pinouts)) where one exists. (A Pmod is a small
plug-in board with a standard connector.)

| programs | default pins | Tiny Tapeout pinout |
|---|---|---|
| `uart_tx`, `uart_rx` | TXD GPIO 1 (`uio[1]`), RXD GPIO 2 (`uio[2]`) | UART, top row |
| `i2c_fast`, `i2c_sniff` | SCL GPIO 2 (`uio[2]`), SDA GPIO 3 (`uio[3]`) | I2C, top row |
| `spi_cpha0`, `spi_cpha1`, `spi_target` | CS GPIO 4, MOSI GPIO 5, MISO GPIO 6, SCK GPIO 7 (`uio[4..7]`) | SPI, bottom row |
| `i2c`, `set_scl_sda` | SDA GPIO 5 (`uio[5]`), SCL GPIO 6 (`uio[6]`) | none, see below |
| `ws2812` | data GPIO 7 (`uio[7]`) | |
| `usb_tx` | D+ GPIO 5 (`uio[5]`), D- GPIO 6 (`uio[6]`) | |
| `usb_edge`, `usb_nrzi` | D+ GPIO 15 (`ui_in[3]`), D- GPIO 16 (`ui_in[4]`) | |
| `swd` | SWDIO GPIO 3 (`uio[3]`), SWCLK GPIO 12 (`uo_out[5]`) | |
| `jtag` | TCK GPIO 8, TDI GPIO 9, TMS GPIO 10 (`uo_out[1..3]`), TDO GPIO 17 (`ui_in[5]`) | |
| `can_tx` | TX GPIO 13 (`uo_out[6]`), RX GPIO 18 (`ui_in[6]`) | |
| `ps2_rx` | data GPIO 15 (`ui_in[3]`), clock GPIO 16 (`ui_in[4]`) | |
| `nec_rx` | GPIO 15 (`ui_in[3]`) | |
| `edges` | GPIO 19 (`ui_in[7]`) | |

* The top row holds a UART Pmod or an I2C Pmod (RXD and SCL share `uio[2]`), the bottom row an SPI Pmod.
* The pico-examples `i2c` program reads SCL with `wait 1 pin, 1`, so it needs SCL one pin above SDA. Both I2C rows have
  SCL one pin below SDA, so it can't sit on them by configuration. `i2c_fast` reads SCL with `wait 1 gpio` and is the
  program for an I2C Pmod, at both rates.
* The SPI controller programs are the pico-examples ones and have no chip select. CS is the machine's SET pin: loading
  leaves it driven high, and the host executes `set pins, 0` (`corollary.exec(sm, 0xE000)`) to select and `set pins, 1`
  (`0xE001`) to release, between frames.
* To talk to the demo board's microcontroller over its serial port, move the UART to GPIO 11 (`uo_out[4]`) and GPIO 15
  (`ui_in[3]`), the Tiny Tapeout pinout for that.

How do you put a program on other pins? The register PINCTRL places a machine's pin groups, but the operand of a
`WAIT GPIO` names an absolute pin. So use `Corollary.retarget` of the host library, which moves the declared pins, the
absolute waits, the inversion masks and the initialization settings together. Its group arguments move all of them by
the same distance. `pin_map` takes an explicit mapping instead, which has to keep the pins of a group next to each other
and the distances that the program relies on. `retarget` and `load` reject a role that the pad can't serve, and name the
pin and the role:

* an output on the input-only GPIO 15..19,
* a released or data-switched pin on the output-only GPIO 8..14,
* an input on GPIO 8..14, where a program reads its own output register. An image with `"feedback": true` may do that.

External parts, voltages, the clock each protocol needs and the level of every pin after reset are one table in
[`docs/info.md`](info.md#external-hardware), "External hardware". In short: every pin is 3.3 V. After reset `uo_out`
drives 0, and every `uio` is an input until the host has run a program's init instructions. So GPIO 13 (CAN TX) rests
dominant, at the level that wins on the bus, and the machine must be brought up before the transceiver, the chip between
this pin and the bus, is enabled. The I2C images are an exception. Their load inverts the output enables of SDA and SCL
before the init instructions set the pin directions, so in between both lines are pulled low for a few register writes,
653 clocks in the runs of [`docs/RTL_PROOF.md`](RTL_PROOF.md).

## Standard settings

**UART:** eight execution cycles per bit, so the rate is the clock divided by eight times the divider.

| baud | divider at 25 MHz | error | divider at 24 MHz | error |
|---|---|---|---|---|
| 9,600 | 326 | -0.15 % | 312 | +0.16 % |
| 19,200 | 163 | -0.15 % | 156 | +0.16 % |
| 38,400 | 81 | +0.47 % | 78 | +0.16 % |
| 57,600 | 54 | +0.47 % | 52 | +0.16 % |
| 115,200 | 27 | +0.47 % | 26 | +0.16 % |
| 230,400 | 14 | -3.1 % | 13 | +0.16 % |

**SPI:** the controller runs at four execution cycles per bit. `spi_cpha0` covers modes 0 and 2 and `spi_cpha1` modes 1
and 3, with CPOL 1 (a clock that rests high) set by inverting SCK in GPIO_OUTINV. Divider 2 or more is needed for the
loopback through the input synchronizer. The SPI target follows mode 0. Each side sees the other through a synchronizer,
two flip-flops that delay every input by two clocks. So against Corollary's own controller the theorems run SCK at 1/16
of the clock (controller divider 4, 1.5625 MHz at 25 MHz). The target watches CS_n between bytes, so a transaction is a
whole number of bytes.

**I2C:** both programs spend 32 execution cycles per SCL period, so at 25 MHz divider 8 gives 97.7 kHz, divider 3 gives
260.4 kHz and divider 2 gives 390.6 kHz.

| program | divider | SCL | SCL low, high | START hold, START setup, STOP setup, bus free | inside |
|---|---|---|---|---|---|
| `i2c` | 8 | 97.7 kHz | 4.8, 5.12 µs | 6.4, 6.4, 6.4, 7.68 µs with two table entries per level | standard mode |
| `i2c` | 3 | 260.4 kHz | 1.8, 1.92 µs | 1.2, 1.2, 1.2, 1.68 µs | fast mode |
| `i2c` | 2 | 390.6 kHz | 1.2, 1.28 µs | not stated | SCL low is under fast mode's 1.3 µs |
| `i2c_fast` | 8 | 97.7 kHz | 5.76, 4.48 µs | 6.4, 6.4, 6.4, 7.68 µs with two table entries per level | standard mode |
| `i2c_fast` | 2 | 390.6 kHz | 1.44, 1.12 µs | 0.8, 0.8, 0.8, 1.92 µs with two entries of free bus after STOP | fast mode |

These are the theorems of `lean/Corollary/Proofs/I2cRates.lean`, `I2cTiming.lean` and `I2cFast.lean`, for a host that
fills the FIFO as fast as it empties. A slower host only lengthens START, STOP and the gaps between bytes. With the
driver through the SPI port, START hold and STOP setup are at least 39 µs at 25 MHz, and the bus free time is at least
143 µs.

The driver, `host/corollary_host.py`, takes care of the rest:

* **Loading.** The I2C images have a temporary pin setting, `init_pinctrl`, with which the init instructions set up both
  SDA and SCL. After them the driver goes back to the program's own SET group of one pin.
* **A transfer.** It takes the echo of each byte out of the RX FIFO before it queues the next byte, checks for NAKs,
  that of the last written byte included, and returns after STOP.
* **Errors.** FIFO and packet waits raise `OSError` after `timeout_ms` (1,000 by default). After an I2C error,
  `i2c_recover(sm)` discards the interrupted transfer and releases the lines.
* **A board reset.** `restore()` reloads the saved images, dividers, CRC setup, inversions and enables. It doesn't
  restore FIFO contents or a transfer in progress.
* **Checking.** `verify()` reads every loaded program word and register back and compares.

## USB low speed

Low-speed USB (1.5 Mbit/s) uses all three machines and the whole program memory, at a clock of 24 MHz, because 1.5
Mbit/s isn't an integer division of 25 MHz. (`tt.clock_project_PWM(24_000_000)` on the demo board supplies 24 MHz.)

* `usb_edge` at address 5 on machine 1 and `usb_nrzi` at 22 on machine 2 are Pico-PIO-USB's edge detector and NRZI
  decoder (MIT license), unchanged, with D+ and D- inverted through GPIO_ININV as they expect. The edge detector finds
  the start of a packet and triggers the decoder once per bit. It resynchronizes on every K to J transition (J and K are
  the two levels of the USB line), so the sender's clock may drift. The decoder turns transitions into bits, drops the
  stuffed zeros and pushes decoded bytes. At the end of packet (interrupt 2) the host reads the decoder's ISR count from
  SMn_ADDR, executes `push`, pops the words and re-arms it.
* `usb_tx` at address 0 on machine 0 has the five words of Pico-PIO-USB's `usb_tx_dmdp`. The host sends codes of 2 bits,
  one per bit on the wire, and each is a jump target: for J, for K, for the end of packet or for the release of the
  lines. As in Pico-PIO-USB the host computes the CRC, the stuffing and the NRZI levels and queues the whole packet
  before starting it.

`usb_setup` loads the three programs. `usb_send` sends DATA0 or DATA1 with up to 3 payload bytes, `usb_token` SETUP, IN
and OUT, `usb_handshake` ACK, NAK and STALL. A packet is at most 62 bits on the wire, SYNC and stuffed bits included.
`usb_receive` returns tokens, data and handshakes with the result of their CRC check. The wiring (the transmit and
receive pairs tied together at the connector, and the pull resistors for each role) is in [`docs/info.md`](info.md).
