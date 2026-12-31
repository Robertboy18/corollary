# Host interface

On the demo board, the microcontroller runs the show. It reads and writes registers over four SPI pins. You can use [the Python driver](../host/corollary_host.py) or follow the transactions below to write your own.

## SPI port

Connect SCK, MOSI and CS_n to `ui_in[0]`, `ui_in[1]` and `ui_in[2]`. Read MISO on `uo_out[0]`. Use SPI mode 0, MSB first. SCK idles low. Sample MOSI on rising edges and change MISO on falling edges. Hold CS_n low for one command byte and four data bytes.

```
byte 0     : rw addr[6:0]      rw = 1 write, 0 read
bytes 1..4 : data[31:0], MSB first
```

The port runs on the clock of the chip, with two-stage synchronizers (two flip-flops in a row) on all three inputs.
Constraints and timing, in clocks of the chip:

* SCK at most 1/8 of the clock: MISO changes three clocks after a falling SCK edge at the pad and must be stable at the
  next rising edge, so each half period of SCK must be at least four clocks. 1 MHz SCK at 25 MHz is comfortable. There
  is no lower limit. The port tests run it at an odd period of 13 clocks and at 101 clocks.
* A read latches the register value, and pops the RX FIFO if addressed, three clocks after the pad rising edge of bit 7
  (the last command bit).
* A write commits three clocks after the pad rising edge of bit 39 and is visible one clock later.
* A transaction is 40 SCK edges, and the host must raise CS_n after the 40th. The bit counter is six bits wide and
  wraps: a transaction of more than 64 edges decodes the bits after the 64th as a second command
  (`test_spi_overlong_transaction`, marked as an expected failure, [`docs/ISSUES.md`](ISSUES.md) R1). The driver never
  sends one. A transaction cut short by CS_n going high before the 40th edge writes nothing. A read that got past its
  eighth edge has already popped its RX FIFO.
* CS_n high resets the bit counter and drives MISO low.

Our test harness, written with cocotb (a Python library for tests of Verilog), uses these numbers to put every host
operation of a scenario on exactly the clock that the Lean model assumed, and `test_write_timing` checks the one for
writes.

## Register map

All registers are 32 bits wide, and an address has 7 bits. In the column for the access, `rw1c` means that writing a 1
clears the bit, and `n` is the number of a machine.

| addr | name | access | contents |
|---|---|---|---|
| 0x00 | CTRL | rw | `[3:0]` machine enable; write 1 to `[7:4]` restarts a machine, to `[11:8]` restarts its divider |
| 0x01 | FSTAT | r | `[3:0]` RX full, `[11:8]` RX empty, `[19:16]` TX full, `[27:24]` TX empty |
| 0x02 | FDEBUG | rw1c | `[3:0]` RX stall, `[11:8]` RX under, `[19:16]` TX over, `[27:24]` TX stall |
| 0x03 | FLEVEL | r | nibbles TX0, RX0, TX1, RX1, ... from bit 0 |
| 0x04 | IRQ | rw1c | `[7:0]` interrupt flags; writing 1 clears |
| 0x05 | IRQ_FORCE | w | writing 1 sets flags |
| 0x06 | GPIO_IN | r | `[19:0]` synchronized pad levels or output feedback after GPIO_ININV; see below for the difference between the two views of a pin |
| 0x07 | GPIO_OUT | r | `[19:0]` pin output register |
| 0x08 | GPIO_OE | r | `[7:0]` pin direction register of the bidirectional pins |
| 0x09 | GPIO_OEINV | rw | `[7:0]` invert output enables of GPIO 0..7 |
| 0x0A | GPIO_OUTINV | rw | `[14:0]` invert driven value of GPIO 0..14 |
| 0x0B | ID | r | 0x434F524F, ASCII `CORO` |
| 0x0C | VERSION | r | 0x00000003 (version 2 added the CRC unit, version 3 input inversion and the shift counts in SMn_ADDR) |
| 0x0D | GPIO_ININV | rw | `[19:0]` invert host GPIO_IN; program reads apply it to GPIO 0..7 and 15..19 |
| 0x10..0x13 | TXF0..3 | w | push one word; sets TX over if the write is rejected after this clock's pop by the machine |
| 0x14..0x17 | RXF0..3 | r | pop one word; returns 0 and sets RX under when empty |
| 0x20 + 8n | SMn_CLKDIV | rw | see [`docs/ISA.md`](ISA.md) |
| 0x21 + 8n | SMn_EXECCTRL | rw | |
| 0x22 + 8n | SMn_SHIFTCTRL | rw | |
| 0x23 + 8n | SMn_ADDR | rw | `[4:0]` program counter; reads also return the ISR bit count in `[13:8]` and the OSR bit count in `[21:16]` |
| 0x24 + 8n | SMn_INSTR | rw | write: execute this instruction immediately (delay ignored, machine need not be enabled); read: the instruction about to execute, which on a disabled machine with nothing injected is the program word at its program counter (see "Reading a program back") |
| 0x25 + 8n | SMn_PINCTRL | rw | |
| 0x26 + 8n | SMn_CRCPOLY | rw | CRC polynomial, see [`docs/ISA.md`](ISA.md) |
| 0x27 + 8n | SMn_CRC | rw | CRC register: read the current value, write to seed it (the write wins over the machine's own update in that clock) |
| 0x40..0x5F | INSTR_MEM | w | `[15:0]` program word; write only at these addresses, read back through SMn_ADDR and SMn_INSTR |

The register map has room for four machines, and the chip has three. Writes to the fourth one's configuration are
masked, so it reads back the reset values (CLKDIV 1, EXECCTRL 0x3E0, SHIFTCTRL 0xC, PINCTRL 0x14000000, CRCPOLY 0,
program counter 0, OSR count 32) and ignores writes. SM3_INSTR reads instruction memory word 0. CTRL bit 3 is writable
and reads back, but enables no machine. Its FSTAT, FDEBUG and FLEVEL fields stay at their reset values. Unmapped writes,
including addresses 0x60..0x7F, have no effect.

A host and a program don't see the same thing on every pin. In GPIO_IN, bits 8..14 are synchronized feedback from the
output only pins after GPIO_OUTINV, and then GPIO_ININV is applied. Program instructions read those pins directly from
the raw output register, before either inversion. For the pins that can be inputs, both views use the synchronized pad
value after GPIO_ININV. A program's GPIOs 20..31 read zero.

Restart clears a machine's ISR, OSR, shift counts, scratch registers, CRC register, delay, pending instruction and stall
state. It keeps the program counter, the FIFOs, the divider, the configuration and the debug flags.

## Cycle ordering

A lot can happen in one clock: the host reads, a machine pops the same FIFO, another one writes a pin. The model
specifies in which order. The Verilog is proved to follow it ([`docs/RTL_PROOF.md`](RTL_PROOF.md)), with the values that
the host reads in a session without a read of GPIO_IN, and compared with it in simulation:

1. a host read observes the state at the start of the clock, and its RX FIFO pop is visible to the machine in the same
   clock;
2. each enabled machine whose divider fires executes, in index order, using the same initial pin snapshot and forwarding
   IRQ updates to later machines;
3. a host write commits and is visible from the next clock;
4. the input synchronizers shift.

A full TX FIFO accepts a host push if the machine pops in this clock. Rejected pushes set TXOVER. The divider counter
freezes while a machine is disabled.

## Bringing up a program

1. Disable the machine and write the program words to an unused range of INSTR_MEM.
2. Write CLKDIV, EXECCTRL, SHIFTCTRL and PINCTRL of the machine, CRCPOLY if the program uses the CRC unit, and
   GPIO_OEINV, GPIO_OUTINV or GPIO_ININV if it needs pins inverted.
3. If the image has `init_pinctrl`, write that temporary PINCTRL, then execute its init instructions through INSTR while
   disabled. Restore the normal PINCTRL after that. I2C needs SET_COUNT = 2 to initialize SDA and SCL, and SET_COUNT = 1
   while running.
4. Write the entry address to ADDR.
5. Enable the machine in CTRL.
6. Exchange data through TXF and RXF, and watch FSTAT, FDEBUG and IRQ.

`firmware/*.json` holds, for each shipped program, the words, the configuration registers, the init instructions,
optional `init_pinctrl`, pin inversions, entry point, `origin` and `relocatable`, produced by the Lean assembler. The
words, wrap bounds and entry are for program address `origin`, which is 0 in every shipped image.
`host/corollary_host.py` is a MicroPython driver that performs these steps from the demo board's microcontroller (an
RP2350 on the current board). `load(sm, fw, origin)` places a program at another address by moving its jump targets,
wrap bounds and entry. An image with `"relocatable": false` takes jump targets from data (`out pc`, `mov pc`) and is
refused at any origin but its own. Of the shipped images that is `usb_tx` only. `load` also rejects overlapping program
ranges, conflicting inversion requirements on shared pins, and pin roles a pad can't serve (an output on GPIO 15..19, a
released or data-switched pin on GPIO 8..14, an input on GPIO 8..14 unless the image says `"feedback": true`). `load`
doesn't flush old FIFO contents. Use reset, or the I2C recovery helper after a failed transfer, before reusing
interrupted state.

## Reading a program back

Program memory is write only at its own addresses. But a disabled machine with no injected instruction reads the word
under its program counter at SMn_INSTR, so writing SMn_ADDR and reading SMn_INSTR reads any word back. The program
counter is then put back. `Corollary.verify()` does this for every loaded program and also compares each loaded
machine's CLKDIV, EXECCTRL, SHIFTCTRL, PINCTRL and CRCPOLY, the inversion registers and the enable mask, and
`Corollary.read_program(via, addr, count)` returns the words. Two limits: a machine that is stalled on an instruction is
refused, and a machine that was disabled between an `out exec` or `mov exec` and the injected instruction reads that
instruction at every address, so restart it first (`Corollary.restart`).

`put`, `get` and `usb_receive` have bounded waits (`timeout_ms`, default 1,000) and raise `OSError` on timeout. I2C
helpers also raise on a target NAK, drain RX between bytes and wait for STOP. Call `i2c_recover(sm)` after an I2C error
before another transfer.

## Reset, power and reselection

Every register resets on `rst_n`, so the chip starts from a known state after the board's reset button or
`tt.reset_project`. The reset is asynchronous on both edges: it is applied through the reset pin of every flip-flop and
released without a synchronizer. The release is safe when the host keeps CS_n high and SCK low across it. Then the next
value of every register equals its reset value, whichever clock edge a flip-flop first sees. There is one exception: the
input synchronizers of the GPIO pads and of MOSI start to follow their pads, and they have two stages for that purpose.
If CS_n is low at the release and SCK doesn't move, the CS_n synchronizer follows its pad as well and nothing else
changes, which is equally safe. What must not happen is an SCK edge during the release. `Corollary(tt)` idles the port
with CS_n high and SCK low. The example scripts toggle `tt.reset_project` before they construct it, with the port lines
as the SDK left them, so construct the driver first when the lines aren't known to be quiet. After reset `uo_out` drives
0 and every `uio` pin is an input until a program's init instructions run ([`docs/info.md`](info.md) has the table).

A Tiny Tapeout chip has many designs, and one of them is selected at a time. When another design is selected, Corollary
is powered down and loses its program, configuration and FIFOs. After selecting it again, reset it and load again.
`Corollary.restore()` does the reload after the caller resets the board. It replays image snapshots, settings made
through `set_clkdiv`, `crc_setup` and `set_gpio_inv`, then the enable mask. It restores the configured CRC seed, not the
live accumulator, FIFOs or an interrupted transfer. Direct register writes aren't recorded for restoration.
