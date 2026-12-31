<!---

This file is used to generate your project datasheet. Please fill in the information below and delete any unused
sections.

You can also include images in this folder and reference them in the markdown. Each image must be less than
512 kb in size, and the combined size of all images must be less than 1 MB.
-->

## How it works

Load a short program to choose how the chip talks to another device. Three state machines share 32 words of 16-bit instruction memory. Like the RP2040’s programmable I/O (PIO), they read pins, write pins and shift bits at precise times. Changing protocols just means changing the firmware.

* It speaks UART, SPI, I2C, PS/2, JTAG, WS2812, CAN, SWD and USB low speed today. SPI runs in all four modes as
  controller and in mode 0 as target. The USB receiver recovers the clock, decodes NRZI (the line code of USB) and
  removes stuffed bits on the chip.
* It listens to an I2C bus as a sniffer, times the edges of an unknown signal, and decodes NEC infrared remotes.
* It supports other firmware with similar timing.

Programs that run at the same time must fit the shared memory and agree on pin use, global inversions and the frequency
of the clock.

Each machine has

* an input shift register, an output shift register and two scratch registers, with 32 bits each;
* a TX FIFO for the words that the host sends and an RX FIFO for the words that it reads, both four deep;
* a 16-bit integer clock divider;
* delay cycles after an instruction, and up to five side-set pins that are written alongside every instruction;
* a CRC (checksum) register with a programmable polynomial. It takes in a bit with each shift of one bit, so a program
  computes the checksum of a USB, CAN, Ethernet or SD card frame as it shifts the bits.

Eight shared interrupt flags let machines synchronize with each other and with the host. Twenty virtual GPIOs map onto
the eight bidirectional pins, seven output only pins and five input only pins. The output enable, the output and the
input of a pin can each be inverted. That makes open drain buses such as I2C (the chips only pull a line low, and a
resistor pulls it high), and programs written for inverted inputs, a matter of configuration.

The host, on the demo board its microcontroller, talks to the chip through a simple SPI port on three input pins and one
output pin. It sends one command byte (read or write plus a 7-bit register address), and 32 bits of data follow. The
registers cover program memory, the configuration of each machine, FIFOs, status, debug flags, interrupts and GPIO
control.

The instruction words are those of the RP2040's PIO. Corollary's assembler gives each of 1,499 instructions the same
word as `pioasm`, the RP2040's assembler. (Between them they cover every operand value and every value of the delay and
side-set field, each in full but not in every combination.) Eleven of the shipped programs are the pico-examples and
Pico-PIO-USB programs word for word, and `tools/pio2corollary.py` converts other `.pio` programs into images for this
chip.

A protocol that has no program yet can be drawn: `out 1 tx --_abcdefgh---` in a text file is a UART frame, with a letter
for each bit that the host chooses. A tool looks for a program that shows this drawing, for a program that listens to it
on a second chip, or for both, and writes a theorem that Lean checks (`tools/draw/` in the repository). A recording can
be played as well: one program of six instructions puts any waveform on GPIO 1, in steps of 440 ns, if the host sends
the levels in time (`tools/draw/replay/`).

We built Corollary in an unusual order: first in Lean 4, a proof assistant, and then in Verilog. The instruction
encoding, the state machine semantics, the register layouts, the assembler and the protocol programs are all written
there, with theorems about them:

* The encoder and decoder are a bijection on all 65,536 words: each word is one instruction and the other way around.
  The register layouts round trip too. Both are checked by Lean's kernel, the small part of Lean that checks proofs.
* Each shipped program has theorems that run it on the model of the whole chip: one transaction from the loaded chip, at
  stated clock dividers, over a finite domain that is usually every data byte. Lean's kernel evaluates every run.
* The UART transmitter has a theorem for any number of bytes at every clock divider from 1 to 65,535, for a host that
  keeps its FIFO fed. The kernel checks this one as well.
* The build fails if any of these theorems depends on an axiom (a statement taken without a proof) other than the three
  of Lean's logic (`propext`, `Classical.choice`, `Quot.sound`).

The RTL (the Verilog source) is a transcription of the Lean model. Yosys, a synthesis tool, makes netlists of it, lists
of the parts of the circuit and of the wires between them, and these are proved to do what the model does, from reset
and for every sequence of input pins:

* Every output signal but the host port's MISO is the model's in every clock. The model gets the register accesses that
  the Verilog's own SPI port decodes.
* A host sees the model's word on MISO in every read of a session, if none of its reads is of GPIO_IN and all of its
  frames are the one SPI frame of 326 clocks that the proof fixes (SCK low for four clocks and high for four).
* Every shipped program has at least one theorem that starts at the SPI pins.

This proof also trusts Yosys's reading of the Verilog, the solver Z3 for the translation into Lean, and compiled code
that checks 258 certificates, the proofs that a SAT solver writes. Each of them leaves an axiom, and the build accepts
those only here. `docs/RTL_PROOF.md` in the repository has the statements, the frame and their limits.

We also compare the two in simulation. The model runs 32 closed loop scenarios (what comes in can depend on what the
chip has sent) and writes down what each pin does in every clock, a golden trace. In these scenarios a UART receiver is
fed 8N1 frames, an SPI controller and an SPI target talk to each other, and an I2C controller talks to a model of a
target while a sniffer listens. A CAN transmitter is acknowledged by a model of a node, a USB packet goes from the
transmitter to the receiver, and random programs run. The cocotb tests replay every scenario through the real SPI port,
and compare the pins on every clock and each host register when it is read. Nine more tests are about the host driver.

The same suite runs on the netlist of gates that the layout is made of, and the scenarios also with the delays of its
cells and wires. That netlist is compared with the Verilog for all states as well (`tools/netlist/` in the repository).
Random scenarios and random single clocks generated by the model are compared with the RTL in the same way on each CI
run, which GitHub starts on every push.

The simulations count clocks. That the logic runs at 25 MHz comes from static timing analysis of the layout. Nothing has
run on silicon yet.

## How to test

Drive the host SPI port from the demo board's microcontroller: mode 0, MSB first, SCK at most 1/8 of the clock (1 MHz is
comfortable at 25 MHz). A transaction is CS_n low, then a command byte `{rw, addr[6:0]}` with `rw = 1` for write, then
four data bytes MSB first, then CS_n high. For a first sign of life read register 0x0B: it returns the ASCII bytes
`CORO`. Every register resets on `rst_n`. Keep CS_n high and SCK low while reset is released. Selecting another design
powers Corollary down, so after selecting it again, reset it and load the program again (`restore()` in the host library
reloads after the caller resets it).

`host/corollary_host.py` is a MicroPython driver for the demo board that does all of the following, and `examples/` has
three complete scripts (`uart_hello.py`, `i2c_scan.py`, `load_firmware.py`). By hand, to run the UART transmitter on
GPIO 1 (`uio[1]`) at 115,200 baud from a 25 MHz clock:

1. Write the four program words of `uart_tx`, 0x9FA0, 0xF727, 0x6001, 0x0642, to registers 0x40..0x43.
2. Configure state machine 0: CLKDIV (0x20) = 27, EXECCTRL (0x21) = 0x8060 (side-set enable, wrap 0..3), SHIFTCTRL
   (0x22) = 0x0C (right shifts), PINCTRL (0x25) = 0x24100421 (out, set and side-set base 1, counts 1, 1, 1).
3. Execute `set pins, 1` (0xE001) and `set pindirs, 1` (0xE081) through INSTR (0x24) to idle the line high.
4. Enable the machine: CTRL (0x00) = 1.
5. Write bytes to TXF0 (0x10). Each appears on GPIO 1 as an 8N1 frame.

To check a load, write an address to SM0_ADDR (0x23) while the machine is disabled and read SM0_INSTR (0x24): it returns
the program word at that address (`verify()` in the host library).

The firmware directory of the repository holds the assembled words and register values of every program, generated by
the Lean assembler:

* UART: the transmitter and the receiver
* SPI: the controller (`spi_cpha0` for modes 0 and 2, `spi_cpha1` for modes 1 and 3) and the target
* I2C: two controllers (`i2c`, the pico-examples program, and `i2c_fast` for 400 kHz and the I2C Pmod pins) and the
  sniffer
* USB low speed: the transmitter, the edge detector and the NRZI decoder
* the CAN transmitter, the SWD host and the JTAG shifter
* the PS/2 receiver, the NEC infrared receiver and the WS2812 driver
* the edge timer and the CRC streaming program

Here is what to know about some of them.

**SPI.** With CPOL 1, set bit 7 (SCK) of GPIO_OUTINV (0x0A) so that SCK idles high. The SPI controller's chip select on
GPIO 4 is driven by the host: execute `set pins, 0` (0xE000) on the machine to select and `set pins, 1` (0xE001) to
release. The SPI target on GPIO 4..7 (CS_n, MOSI, MISO, SCK) answers a mode 0 controller. Against Corollary's own
controller its theorems run SCK at 1/16 of the clock. Push its reply bytes to its TX FIFO as `b << 24` before the
controller selects it, and read what it received, right justified, from its RX FIFO.

**I2C.** On an I2C Pmod load `i2c_fast` (SCL on GPIO 2, SDA on GPIO 3): divider 2 gives 390.6 kHz with every bus time
inside fast mode, divider 8 gives 97.7 kHz. The pico-examples program `i2c` (SDA on GPIO 5, SCL on GPIO 6) is inside
fast mode at divider 3, 260.4 kHz. At divider 2 its SCL low time is 1.2 us, under the fast mode minimum. I2C
initialization temporarily needs SET_COUNT = 2 for SDA and SCL, then SET_COUNT = 1 for the running program. The image's
`init_pinctrl` and the driver handle this.

**Two programs at once.** Load the second at an origin above the first (`load(sm, fw, origin)` in the host library).

**CAN.** The host does the encoding: it computes the CRC-15, inserts the stuff bits and packs the frame into FIFO words
(`canWords` in `lean/Corollary/Programs/Can.lean`). In front of them it puts a header with the bit counts before and
after the ACK slot. The machine on GPIO 13 does the bit timing at 1 Mbit/s (divider 5, five execution cycles per bit)
and drives the ACK slot recessive, at the level that any other node can override. Inside that slot it samples the
transceiver's RXD on GPIO 18 and pushes the level to its RX FIFO: 0 means a node acknowledged the frame. It's a
scheduled transmitter: it doesn't wait for an idle bus, takes no part in arbitration (which decides who goes on when
several nodes start at once), detects no errors and doesn't retransmit. So use it where Corollary is the only node
transmitting at that time.

**USB low speed** (1.5 Mbit/s) takes all three machines and the whole program memory, with a 24 MHz clock: `usb_tx` at
address 0 on machine 0, `usb_edge` at 5 on machine 1 and `usb_nrzi` at 22 on machine 2.

* The receiver is Pico-PIO-USB's. It recovers the bit clock from the transitions, decodes NRZI, drops the stuffed bits,
  detects the end of packet (interrupt 2) and pushes decoded bytes. After interrupt 2 the host reads the decoder's ISR
  count from SMn_ADDR, executes `push` on it, pops the words and re-arms it (`usb_receive` in the host library).
* To send, the host computes the CRC, the stuffing and the NRZI levels itself, queues the packet's codes in the stopped
  transmitter and runs its `start` instruction. A packet is at most 62 bits on the wire: `usb_send` sends DATA0 or DATA1
  with up to 3 payload bytes, `usb_token` SETUP, IN and OUT, `usb_handshake` ACK, NAK and STALL. `usb_tx` runs only at
  program address 0.
* This is the signaling layer, not a USB device: answering a token within a few bit times is beyond the SPI port.

**Listening.** The sniffer, the edge timer and the infrared receiver drive no pin.

* `i2c_sniff` pushes one word per byte on the bus, `(byte << 1) | nak`, 0xFFFFFFFF for a STOP and 0xFFFFFFFE for a
  repeated START. Run it at divider 1.
* `edges` pushes one word `w` per level change of GPIO 19. If bit 31 is set, it means a low phase of `2 * (~w) + 4`
  execution cycles, and if it's clear, a high phase of `2 * w + 4`.
* `nec_rx` pushes one word per frame: address, inverted address, command and inverted command from the low byte up.

## External hardware

The chip needs its clock, its reset and the SPI host, all of which the demo board's microcontroller provides. Every pin
is a 3.3 V digital pin. A protocol also needs a device to talk to and the parts in this table, on a Pmod (a small
plug-in board). GPIO 0..7 are `uio[0..7]`, GPIO 8..14 are `uo_out[1..7]` and GPIO 15..19 are `ui_in[3..7]`. The pins in
the table are the defaults of the shipped images and can be moved by configuration.

| protocol | pins | parts and values | voltage | clock |
|---|---|---|---|---|
| UART | TXD GPIO 1, RXD GPIO 2 (UART Pmod, top row) | a 3.3 V serial adapter or UART Pmod; TXD is undriven until the program is loaded, so a pull-up of about 10 kOhm to 3.3 V keeps the line idle | 3.3 V | 25 MHz (divider 27 for 115,200 baud) |
| UART to the board's USB serial port | TX GPIO 11 (`uo_out[4]`), RX GPIO 15 (`ui_in[3]`), by `Corollary.retarget` | none; GPIO 11 drives 0, a break, from reset until the program is loaded | 3.3 V | 25 MHz |
| SPI controller | CS GPIO 4, MOSI GPIO 5, MISO GPIO 6, SCK GPIO 7 (SPI Pmod, bottom row) | a 3.3 V SPI peripheral; CS is undriven until the program is loaded, so a pull-up of about 10 kOhm on CS keeps the peripheral deselected | 3.3 V | 25 MHz |
| SPI target | CS_n GPIO 4, MOSI GPIO 5, MISO GPIO 6, SCK GPIO 7 | a 3.3 V SPI controller in mode 0; the theorems run SCK at 1/16 of the clock, and nothing is shown for a faster SCK; MISO is released while CS_n is high | 3.3 V | 25 MHz |
| I2C, `i2c_fast` | SCL GPIO 2, SDA GPIO 3 (I2C Pmod, top row) | pull-ups to 3.3 V on SDA and SCL: 4.7 kOhm at 100 kHz, 2.2 kOhm at 400 kHz; most I2C Pmods carry them | 3.3 V | 25 MHz (divider 2 or 8) |
| I2C, `i2c` | SDA GPIO 5, SCL GPIO 6 | the same pull-ups | 3.3 V | 25 MHz (divider 3 or 8) |
| I2C sniffer | SCL GPIO 2, SDA GPIO 3, inputs only | wires to the bus being watched, common ground | 3.3 V bus | 25 MHz |
| edge timer | GPIO 19 (`ui_in[7]`) | a wire to the signal, common ground | 3.3 V signal | any |
| NEC infrared | GPIO 15 (`ui_in[3]`) | a 38 kHz infrared receiver module powered from 3.3 V (TSOP382 family or similar), its output on the pin | 3.3 V | 25 MHz (divider 1,339) |
| PS/2 | data GPIO 15, clock GPIO 16 | PS/2 is a 5 V open collector bus: 5 V supply for the device, pull-ups to 5 V on clock and data if the device has none, and a level shifter from each line to the 3.3 V input (a buffer with 5 V tolerant inputs powered from 3.3 V, or a resistor divider) | 5 V bus, 3.3 V at the pins | 25 MHz |
| JTAG | TCK GPIO 8, TDI GPIO 9, TMS GPIO 10, TDO GPIO 17 | a 3.3 V target; level shifting for any other | 3.3 V | 25 MHz |
| SWD | SWDIO GPIO 3, SWCLK GPIO 12 | a 3.3 V ARM Cortex-M target | 3.3 V | 25 MHz |
| WS2812 | data GPIO 7 | LEDs powered from 5 V ask for a data high level of 0.7 x 5 V = 3.5 V, above a 3.3 V output: use a 5 V buffer with TTL input thresholds (74AHCT125 or 74HCT) on the data line, or power the first LED from a lower voltage | 3.3 V data, 5 V supply | 24 MHz for 800 kHz, with a zero bit high for 250 ns; 25 MHz gives 833.3 kHz and 240 ns, 10 ns under the 250 ns minimum of the WS2812B datasheet |
| CAN | TX GPIO 13 to the transceiver's TXD, its RXD to GPIO 18 | a 3.3 V CAN transceiver (SN65HVD230 or similar) and the bus's 120 Ohm termination. GPIO 13 is 0, dominant, from reset until the program is loaded: keep the transceiver in standby or silent mode until `load` has run, then enable it | 3.3 V | 25 MHz for 1 Mbit/s |
| USB low speed | D+ to GPIO 5 and GPIO 15, D- to GPIO 6 and GPIO 16 | the transmit pair (GPIO 5, 6) and the receive pair (GPIO 15, 16) are separate pins and must be tied together at the connector, D+ to D+ and D- to D-. As a low speed device: 1.5 kOhm from D- to 3.3 V. In a host role: 15 kOhm from D+ to ground and 15 kOhm from D- to ground | 3.3 V | 24 MHz, not 25 MHz |

USB and CAN can't share a setup: they need different clocks, and USB takes all three machines. USB at 25 MHz would run
4.2 % fast, outside what the receiver theorems cover.

Level of every pin after reset, until the host has run a program's init instructions:

| pins | after reset |
|---|---|
| `uio[0..7]` (GPIO 0..7) | inputs, not driven (`uio_oe` = 0) |
| `uo_out[1..7]` (GPIO 8..14) | driven low |
| `uo_out[0]` (host MISO) | driven low; it carries data only while CS_n is low |
| `ui_in[3..7]` (GPIO 15..19) | inputs |

So after reset the I2C lines are released, the UART, SPI and WS2812 pins on `uio` float until loaded, JTAG TCK, TDI and
TMS and SWCLK are low, and CAN TX is dominant. Loading a program (`Corollary.load`) runs its init instructions, which
set the idle levels: UART TXD high, SPI CS high and SCK low, I2C released, WS2812 data low, CAN TX recessive.

While an I2C image loads, SDA and SCL are both pulled low for a few register writes, because the output enables are
inverted before the init instructions set the pin directions. That is 653 clocks, 26 us, in the runs of
`docs/RTL_PROOF.md`, and longer through the driver, whose SPI is slower. If other devices already use the bus, connect
the chip to it after `load` has run.

On the demo board the microcontroller drives every `ui_in` pin by default. The driver turns `ui_in[3..7]` back into
inputs when it starts, so that a Pmod can drive GPIO 15..19.
