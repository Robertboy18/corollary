# Design notes

I wanted to be able to add a protocol after the chip was made. You load programs into three state machines that share 32 words of memory. Each state machine has its own CRC unit. Here’s what fit in 8 × 4 Tiny Tapeout tiles on IHP’s SG13CMOS5L process.

Why call it Corollary? Once we connect the Verilog to the Lean model, a proof about a program in the model gives us a result about the pins. That result is the corollary.

I started with Lean 4. The instruction set, cycle model, registers, assembler and protocol programs were all there before the RTL. That gave us a few things to check right away.

* The encoder and the decoder are a bijection on all 65,536 instruction words: every word is exactly one instruction.
* Each shipped program has theorems that run it on the model of the whole chip: one transaction from the loaded chip at
  stated dividers, over a finite domain that is usually every data byte.
* One program, the UART transmitter, has a theorem for streams of any length at every clock divider, and the receiver
  has one at divider 1 (`uart_rx_stream`, on the netlists).

The Verilog, or RTL (register transfer level, the usual word for hardware described register by register), is a
transcription of the Lean semantics. That it does what the model does is a theorem too. For every sequence of input pins
from reset, the netlists that Yosys makes of it (lists of registers, operations and wires) give the model's level on
every output signal but MISO, on every clock. The model gets the register accesses that the SPI port in these netlists
decodes. And a host sees the model's word on MISO in every read of a session, if none of its reads is of GPIO_IN and all
of its frames are the one of 326 clocks that the proof fixes clock by clock (SCK low for four clocks and high for four).
So every shipped program has at least one theorem that holds for the RTL, from reset and starting at its SPI pins.
[`docs/RTL_PROOF.md`](RTL_PROOF.md) has the statements, the frame and their limits.

We also compare the RTL with the model on every clock of 32 scenarios. These are closed loop: what comes in can depend
on what the chip has sent. And there are random scenarios and random single clocks, generated on each run. The same
harness runs the suite on the routed gate level netlist, the gates of the finished layout.

## The chip

* Three state machines with the instruction encoding of the PIO, the programmable I/O of the RP2040 (the chip on a
  Raspberry Pi Pico): eight opcodes, side-set and delay, autopush and autopull, program wrap, eight shared interrupt
  flags. ([`docs/ISA.md`](ISA.md) says what these are.)
* A shared program memory of 32 instructions, TX and RX FIFOs of four words for each machine, and a 16-bit clock divider
  for each.
* A CRC unit in every machine.
* Twenty virtual GPIOs over the Tiny Tapeout pins, with output, output enable and input inversion for each pin.
* A mode 0 SPI port for the host, the demo board's microcontroller: a command byte and 32 data bits for each register
  access.
* A 25 MHz clock, with the timing closed in all three corners (slow, typical and fast silicon) and no slew, capacitance
  or fanout violations. The measured figures of the layout are in [`docs/RESULTS.md`](RESULTS.md).

[The list of all pages](README.md) says where the instruction set, the registers, the proofs and the results are.

## Why a PIO style engine

The competition asks for a chip that implements protocols in firmware with exact timing. The RP2040's PIO, a block of
small state machines for the pins, is the best known answer to that brief. People have written programs for it since
2021, when the chip came out. So Corollary keeps its instruction encoding and semantics wherever the area allows. The
payoff is immediate: the UART programs, the two SPI controllers, `i2c`, `ws2812` and `nec_rx` are the pico-examples
programs, and the USB programs are Pico-PIO-USB's. They run on the Lean model and on the RTL without change. (`i2c_fast`
is derived from `i2c`, and we wrote the other eight.)

That the words are the same is a theorem and not an observation. `lean/Corollary/Proofs/Pioasm.lean` states that
Corollary's assembler gives each of 1,499 instructions the word that pioasm gives it. (They cover the operand encodings
and the delay and side-set field, each in full, not their product.) It also states that eleven shipped programs assemble
to pioasm's output for the upstream sources. `tools/pio2corollary.py` converts other `.pio` programs
([`docs/TUTORIAL.md`](TUTORIAL.md)).

What does Corollary drop from the PIO? The fractional divider, FIFO joining, DMA request lines (DMA moves data between
memory and a block without the processor), the input synchronizer bypass and the version 1 additions, those of the
RP2350. All of these are left out for area. Its restart, FIFO timing, pin views and host register layouts also differ.
[`docs/ISA.md`](ISA.md) has the full list that a port has to account for. What does it add?

* An SPI host port, since there is no processor on the die.
* Output, output enable and input inversion at chip level, which the RP2040 has in its GPIO block, so that open drain
  buses and programs written for inverted inputs need no changes.
* A CRC register in every machine.

## What Corollary does differently from the PIO, and why

The encoding is the same so that existing programs and the habits of their authors carry over. Corollary differs in five
places.

* **A CRC unit on the shift path.** Every protocol here that ends a frame with a checksum uses a CRC. Computed on a host
  behind an SPI port it can't keep up with a receiver, and computed in PIO instructions it doesn't fit a memory of 32
  words. A machine already handles its bits one at a time, so with one configuration bit every one bit `in` or `out`
  also clocks that bit into a 32-bit register with a programmable polynomial. Programs reach the register through two
  `mov` encodings that the RP2040 leaves reserved, so no PIO program changes meaning.
* **Every word has a meaning, and only one.** Every 16-bit word is an instruction with defined behavior, reserved field
  values included. Encoding the decoded instruction gives the word back (`encode_decode`, `decode_encode`, checked by
  Lean's kernel, the part of Lean that checks proofs). There is no undefined behavior for the RTL to pick. That is what
  lets the random scenarios fill the program memory with arbitrary words and still compare RTL and model in every clock.
* **The autopull rule.** With autopull a machine fetches its next word without an instruction for it. Here the OSR, the
  register whose bits go out, is refilled at the start of every instruction except `pull`, so no execution cycle needs
  two FIFO pops and the FIFO has one read port. Autopush, the same for the words that come in, stalls before it shifts.
  Both differ from the RP2040 only in corner cases, listed in [`docs/ISA.md`](ISA.md).
* **A host port instead of a bus.** There is no processor on the die, so every register sits behind a mode 0 SPI port:
  program memory, configuration, FIFOs, and an instruction register that executes a word at once. So do the shift
  counts, which let the host collect the last partial word of a USB packet, and the word under a stopped machine's
  program counter, which lets it read a loaded program back.
* **Inversion registers at the pads.** Output enable inversion makes a pin open drain, output inversion gives SPI its
  clock polarity, and input inversion runs programs written for inverted inputs (Pico-PIO-USB's receiver). The RP2040
  has these in its GPIO block. Here they are three registers of the chip.

## Architecture

![Block diagram: the SPI port, the program memory, three state machines with FIFOs and CRC units, and the pin registers](figures/chip.svg)

The same with the registers and the ports of the memory:

```
                 ui_in[0..2]                          uio[7:0]  uo_out[7:1]  ui_in[7:3]
                 SCK MOSI CS_n                          ^  ^        ^            |
                     |                                  |  |        |            v
              +------v------+     registers      +------+--+--------+----+  +---------+
              |  host SPI   |<------------------>|  pin output / direction |  | 2-stage |
              |   target    |  addr/rd/wr/data   |  registers, inversion   |  | sync,   |
              |             |                    |                         |  | invert  |
              +------+------+                    +---^----^----^----^------+  +----+----+
                     |                               |    |    |    |              |
     +---------------+---------------+               |    |    |    |    pin view  |
     |   program memory 32 x 16      |   3 read      |    |    |    |<-------------+
     |   config 3 x (16+21+17+32+32) |   ports       |    |    |    |
     |   CTRL FSTAT FDEBUG FLEVEL    |               |    |    |    |
     |   IRQ  GPIO_*  ID VERSION     |            +--+-+ +-+--+ +-+--+
     +-------------------------------+            |SM0 |>|SM1 |>|SM2 |  pin and irq chain
                                                  +----+ +----+ +----+
      each SM: pc, X, Y, ISR, OSR, CRC, shift counts, delay, divider, exec slot,
                TX FIFO 4x32, RX FIFO 4x32, debug flags
```

What happens in one clock? First a host read looks at the state, and pops an RX FIFO if it addresses one. Then the
machines execute (if their dividers fire) in index order. They all read the same snapshot of the pins, forward IRQ
updates to later machines, and merge their output writes in that order. Then the host write commits and the
synchronizers shift. The chain through the machines is combinational and shallow (two masked updates per machine), and
it gives us for free the rule of the model that the machine with the higher number wins.

Every machine has a shared rotate and mask path for its pin group write and another for its side-set, rather than one
for each opcode. That refactor alone took 10 % off the design.

## Host port

Mode 0 SPI, with one command byte and four data bytes in each transaction. The port is fully synchronous to the clock of
the chip, behind two-stage synchronizers: two flip-flops in a row for every input, because it changes whenever it likes.
Reads latch their value at the end of the command byte (and pop an RX FIFO then), writes commit after the last data bit.
The demo board's microcontroller (an RP2350 on the current board) talks to it from MicroPython
(`host/corollary_host.py`).

SCK must be at most 1/8 of the clock, because MISO is produced three clocks after the falling edge. A transaction must
end after its 40th edge: the bit counter wraps after 64 edges, so a longer one decodes a second command (an open issue,
[`docs/ISSUES.md`](ISSUES.md) R1). Program memory has no read address of its own. The host reads a loaded program back
through a stopped machine, whose SMn_INSTR register shows the word under its program counter
([`docs/REGISTERS.md`](REGISTERS.md)).

## The Lean first method

The model came first and the RTL second. That order changed the design in ways that would have been painful the other
way round:

* The instruction set is a bijection with the 16-bit words by construction. Reserved fields are represented explicitly,
  with deterministic behavior, instead of "undefined behavior" that the RTL would have to be reverse engineered for.
* Does a machine see this clock's host pop? Which machine wins a pin write? When does an instruction that the host
  executes run? Such questions about the order of things in one clock were settled once, in a pure function, and the RTL
  was written to match it.
* The autopull rule was adjusted in the model ("refill before every instruction except `pull`") so that no execution
  cycle ever needs two FIFO pops, which keeps the RTL's FIFO single ported. The difference would otherwise have shown up
  in the lockstep tests as a mystery.
* The SPI limitation at divider 1 (SCK at a quarter of the clock) was found as a false theorem, not as a failure in the
  field. The two-stage synchronizer makes `in pins` sample the previous bit. It is recorded as `spi_loopback_div1_fails`
  and in the register documentation.

All registers use the asynchronous reset pin of the flop cells. [`docs/VERIFICATION.md`](VERIFICATION.md) has the
finding from the gate level simulation that made us change from a synchronous reset.

And did the tests find anything after that? The lockstep harness caught one real discrepancy when we brought up the RTL,
a shift by one clock. It turned out to be the harness, which sampled registered outputs before the nonblocking
assignments had settled. Moving all sampling and driving to the falling edge fixed it, and every scenario passed
unchanged. A separate review later found four places where the RTL differed from the model, in behavior that the suite
hadn't exercised:

* a host write to a full TX FIFO in the clock in which the machine pops it,
* `mov status` during an autopull refill,
* writes to unmapped addresses that reached program memory,
* GPIO_IN for the output only pins.

Each is a scenario now. A precise model makes the RTL checkable; it doesn't make the check complete.

## How many machines

The RTL and the model are written for up to four machines (the register map has four slots), and an early build with
four passed the lockstep suite of its time. Four didn't fit the first floorplan: at 6x4 tiles, then the largest size
that the shuttle tools accepted, the design with four machines filled 52 % of the die and detailed routing stalled at
30,000 violations. So the first layout that was signed off had two machines. Two later changes made room for a third:

* Tiny Tapeout added an 8x4 tile size for this process: 1,724 x 711 µm, a third more area.
* The pin registers now store only the bits that anything can observe, the values of GPIO 0..19 and the directions of
  GPIO 0..7. In the model they are 32-bit words, and the first RTL kept all 32 bits. So synthesis kept 36 flip-flops
  that no output and no host read could see, together with their share of the pin chain through every machine. With the
  narrower registers, global routing of the design with three machines at 8x4 went from 1,987 overflowing routing cells
  to none, although the same run also added the CRC unit's logic.

What we send in is three machines at 8x4 tiles (`NSM = 3` in `tt_um_robertboy18_corollary.sv`, `numSM = 3` in
`Config.lean`). We did try four at 8x4: 475,000 µm² of cells after synthesis and 41 % utilization after placement. It
spent 45 minutes in global routing without clearing its overflow, and we stopped the run. On this process signals route
on Metal2 to Metal4 only, and Metal3 is the single horizontal layer. That layer is the limit, and not the cell area.

The RTL generates configuration registers for all four slots. Writes to the slot of the absent fourth machine are
masked, so its 118 flip-flops (16 + 21 + 17 + 32 + 32) only ever hold their reset values, and Yosys removes them: the
netlist has 2,584 flip-flops. The slot reads back reset values and ignores writes, which is what the model specifies
(`ChipState.cfg` returns the default configuration for a slot that is out of bounds, and `setCfg` ignores it). We tried
a version that declared registers only for the built machines and returned named constants. It has the same function but
gave a larger netlist, and its two re-hardens (new layouts) missed hold or slew, so the RTL keeps the four slots.
SM3_INSTR reads instruction memory word 0, and CTRL bit 3 is writable but enables no machine.

## The CRC unit

The checksum that USB, CAN, Ethernet, SD cards, SMBus and Modbus put at the end of a frame is a CRC: a linear feedback
shift register clocked once per bit. Computed on the host it can't keep up with a receiver, and computed in PIO firmware
it costs more instructions than the program memory of 32 words has. A machine already handles its bits one at a time, so
the CRC sits on the shift path. If SHIFTCTRL asks for it, every one bit `in` or `out` also clocks that bit into a 32-bit
register, which shifts right for reflected CRCs or left for the others. The polynomial is a register too, so one unit
serves any CRC up to 32 bits, and two machines can run different CRCs at the same time (the `crc` scenario runs CRC-32
and CRC-15/CAN at once). Programs reach the register through two `mov` encodings that the RP2040 leaves reserved.
Programs that use only defined RP2040 encodings don't select the CRC register.

Only one bit shifts clock the unit. That keeps one CRC step per execution cycle, a single layer of XOR gates behind a
multiplexer. An update by a whole byte would chain eight steps. Serial protocols shift one bit at a time anyway. We
didn't measure its area on its own: the synthesis comparison in [`docs/RESULTS.md`](RESULTS.md) changed the pin
registers in the same step.

## Why there is no 10 Mbit Ethernet

10BASE-T is Manchester coded: 20 million symbols per second, two for each bit. A machine can emit one symbol per
execution cycle (`out pins, 1` with no delay takes just one), so a clock of 20 MHz would transmit the symbol stream.
Three things stop it here:

* **Feeding it.** A symbol stream at 20 MHz is 625,000 FIFO words per second. The host port is a 1 MHz SPI bus that
  delivers about 25,000 words per second, and the FIFO holds four words. A minimal frame needs 8 bytes of preamble and
  64 bytes of frame, 1,152 symbols, 36 words. The machine would run dry after 128 symbols. The PIO based Ethernet demos
  on the RP2040 work only because a DMA engine streams from a large RAM.
* **Receiving it.** Recovering Manchester data needs at least two samples per symbol, 40 MHz, and the input synchronizer
  costs two clocks of latency on top. Our clock is 25 MHz.
* **The wire.** 10BASE-T needs a transformer coupled differential driver and link pulses, and there is no room for that
  on a digital Tiny Tapeout tile.

The checksum isn't the obstacle: the CRC unit computes CRC-32 as the bits go out. The instruction set could do the rest
too. The chip's host interface and its memory couldn't.

## USB on the chip, and why it stops at the signaling layer

Receiving USB is the hard real time half. The bit clock has to be recovered from the transitions of a sender that runs
up to 1.5 % off. NRZI, USB's line code in which a change of level is a 0, has to be decoded and the stuffed bits removed
as they arrive. Corollary does that on the chip with Pico-PIO-USB's receiver. An edge detector resynchronizes on every K
to J transition (every other transition of the line) and triggers an NRZI decoder once per bit. These are two programs
of 17 and 10 instructions written for the RP2040's PIO, and they run unchanged. Two small additions made that possible:
input inversion (GPIO_ININV), which the programs assume, and the ISR bit count in SMn_ADDR, which lets the host collect
the last partly filled word of a packet. With the transmitter of five instructions the three programs fill the program
memory exactly, one program per machine.

For DATA0 payloads `[b, 0x5A]`, with every byte `b`, the receiver theorems check five discrete bit periods of the
sender: 16, 15.76, 16.24, 15.5 and 16.5 clocks, at a fixed launch phase. The endpoints are ±3.125 % in period, or
+3.23/-3.03 % in frequency. That doesn't establish a continuous tolerance interval, or all launch phases.

Sending isn't time critical once the packet is queued. So as in Pico-PIO-USB the host computes the CRC, the stuffing and
the NRZI levels, and the transmitter turns its codes into J, K and the end of packet. The transmitter has the five words
of Pico-PIO-USB's `usb_tx_dmdp`. Its codes are jump targets (`out pc, 2`), so it runs only at program address 0, and its
image is marked not relocatable. The four word FIFO holds 64 codes, so a packet is at most 62 bits on the wire, SYNC and
stuffed bits included. That's a handshake (16 bits), a token (32 bits and at most 2 stuffed), or a DATA packet with up
to 3 payload bytes. The 8 byte data stage of a control transfer doesn't fit, and with all 32 program words in use there
is no room for a transmitter that stuffs and encodes on the chip.

A USB device also has to answer a token with a handshake within 7.5 bit times, about 5 µs. One register access through
the SPI port takes at least 12.8 µs at 25 MHz, and receiving a packet takes several accesses. To answer in time, the
decision has to be made on the die, which is beyond an engine for bits. So Corollary is a USB signaling layer and not a
device.

## Throughput of the host link

How fast can the host stream? Everything that it sees goes through register accesses, and the FIFOs hold four words, so
the time of one access is the bound. Every access is one 40-bit SPI transaction. On the chip's side the limit is the SCK
rate, 1/8 of the clock: 12.8 µs per access at 25 MHz.

The demo board's microcontroller bit-bangs the transaction from MicroPython through the SDK's port objects, 83 writes of
`ui_in` and one read of it, plus 32 reads of `uo_out` when the access is a read. Under the MicroPython Unix port on a
server (v1.29.0, one core, against a stand-in board) that takes 134 µs per read and 106 µs per write. That is the
interpreter on a server and not an RP2350. Nothing has been measured on a board, and our estimate for one is
milliseconds per access. Write T for the time of one access. To measure it on a board:

```python
t = time.ticks_us(); [corollary.read(Corollary.ID) for _ in range(200)]; print(time.ticks_diff(time.ticks_us(), t) / 200)
```

Accesses per driver call, counted on the stand-in board: `put` is two (FSTAT, TXF), `get` two (FSTAT, RXF), `spi_xfer`
four. An I2C byte is six, since the helpers also read IRQ for a NAK at every step, and a transfer costs 32 more for
START, address, STOP and the end check. Loading `uart_tx` is 15, and `verify()` of two programs of 13 words is 49.
Sending a USB packet of n words is n + 3 and receiving one n + 7.

What does that mean for each protocol?

* **UART transmit.** The host paces it: 1 / (2T) bytes per second, nothing is lost.
* **UART receive.** The receiver keeps four bytes in the RX FIFO and a fifth in its shift register, waiting at `push`. A
  sixth byte sent back to back is lost, and the RX stall flag in FDEBUG is set from the fifth byte on (checked on the
  RTL at 115,740 baud in `test_uart_burst_with_the_host_away`). So bursts of up to five bytes are received at any baud
  rate if the sender then waits for the host. A continuous stream needs 2T under one byte time: 9,600 baud needs T under
  0.52 ms, 115,200 baud under 43 µs. With T = 2 ms a continuous stream is sustained at 250 bytes per second, 2,400 baud.
  Even at the 134 µs measured on the server the limit is 37 kbaud.
* **SPI controller.** The bit rate inside a byte is the machine's (up to 3.125 MHz at divider 2). The host sets the byte
  rate, 1 / (4T) with `spi_xfer`, and SCK rests between bytes, so nothing is lost.
* **SPI target.** The outside controller sets the pace. Four bytes are held, and further ones are dropped by
  `push noblock` with the RX stall flag set, so sustained input is 1 / (2T) bytes per second.
* **I2C.** The program holds SCL low between bytes until the host supplies the next record, so the bus is stretched and
  nothing is lost: 1 / (6T) bytes per second. SMBus devices time out after 25 ms of low clock, which needs T under about
  4 ms. `examples/i2c_scan.py` spends 59 accesses on each address that doesn't answer, so a scan of 112 addresses is
  about 6,600 accesses.
* **I2C sniffer and edge timer.** The sniffer pushes one word per byte on the bus and blocks when the RX FIFO is full,
  missing clock pulses. The edge timer pushes one word per edge and drops words when it is full, with the RX stall flag
  set. Both keep four words, so they capture a short burst completely and a continuous signal only at up to 1 / (2T)
  words per second.
* **CAN.** One frame is a header word and 47 + 8n + s bits (n data bytes, s stuffed bits) in 32-bit words. Queued in the
  stopped machine, the four word FIFO holds a header and 96 bits. That's every frame with up to 4 data bytes (at most 95
  bits), 5 bytes when s is at most 9, and 6 when s is at most 1. Longer frames need the fifth word pushed while the
  frame is on the wire, within 96 bit times of the start: 96 µs at 1 Mbit/s, 768 µs at 125 kbit/s, 4.8 ms at 20 kbit/s.
  If the word is late the machine stalls and stretches a bit, which other nodes see as an error. With T in milliseconds,
  8 byte frames are therefore limited to tens of kbit/s. The theorems don't show this: they use a host that writes a
  word in any clock the FIFO has room, and the `can_tx` scenario sends 1 and 2 byte frames. This paragraph is arithmetic
  from the frame format in `lean/Corollary/Programs/Can.lean`, and we haven't simulated it with a slow host.
* **USB.** A packet is queued whole (at most four words) and received whole, so the link doesn't limit the packet
  itself. It rules out answering within the bus turnaround time, as the USB section says.

`Corollary._txn` is the only place in the driver that touches the pins, so a faster transport is a subclass that
replaces it.
