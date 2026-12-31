# Corollary instruction set

Most of the time you’re just reading a pin, shifting a bit or waiting a few clocks. Here’s how the nine instructions work. If you’ve used the Raspberry Pi Pico’s PIO, I’d start with [what’s different](#compatibility-with-the-rp2040-pio).

Here’s the vocabulary I’ll use.

* A state machine executes one 16-bit instruction per **execution cycle**, and the clock divider decides how many clocks
  of the chip that takes.
* It has two scratch registers, **X** and **Y**, and two shift registers: the **OSR** (output shift register) holds a
  word that goes out bit by bit, and the **ISR** (input shift register) collects the bits that come in.
* The host puts words into the **TX FIFO** and takes words from the **RX FIFO**, two queues of four words.
* To **stall** is to wait on the same instruction until it can go on.

The reference definition is in Lean, `lean/Corollary/ISA.lean` for the encoding and `lean/Corollary/SM.lean` for the
semantics. What follows is the same in words.

## Word format

```
 15 14 13 | 12 11 10 9 8 | 7 6 5 4 3 2 1 0
  opcode  |  delay/side  |     payload
```

Every 16-bit word is a valid instruction (`Corollary.decode` is total) and encoding it back gives the same word
(`Corollary.encode_decode`, `Corollary.decode_encode`). Reserved field values are kept as distinct encodings, so nothing
is lost in either direction. What they do depends on the opcode: reserved IN sources shift zeros, the reserved MOV
operation 11 acts as an ordinary move, and ignored IRQ bits don't suppress the flag operation. So not every reserved
encoding is a no-op.

### Delay and side-set

An instruction can do two things on the side: set a few pins of its own (the side-set), and wait some execution cycles
after it's done (the delay). Bits 12:8 hold both. How they are split is a property of the state machine's configuration,
not of the instruction:

| side-set count `s` | optional side-set | layout of bits 12:8 |
|---|---|---|
| 0 | off | `delay[4:0]` |
| `s` | off | `side[s-1:0]` then `delay[4-s:0]` |
| `s` | on | `enable`, `side[s-1:0]`, `delay[3-s:0]` |

Side-set data is written to `sidesetCount` pins starting at `sidesetBase` (or to their directions when `sidePindir` is
set) on every attempt to execute the instruction, including attempts that stall. Side-set wins over an instruction's
write to the same pin or direction. Delay cycles come after the instruction completes, and a stalled attempt has no
delay. An instruction that the host writes through INSTR runs with its delay ignored. So does an `out exec` or a
`mov exec` itself, but the instruction that it hands over to run next keeps its own delay.

## Instructions

Payload fields are bits 7:0. Bit counts of 0 mean 32.

| opcode | mnemonic | payload | meaning |
|---|---|---|---|
| 000 | `jmp cond, addr` | `cond[7:5] addr[4:0]` | if `cond` holds, `pc := addr` |
| 001 | `wait pol src, idx` | `pol[7] src[6:5] idx[4:0]` | stall until the source equals `pol` |
| 010 | `in src, n` | `src[7:5] n[4:0]` | shift `n` bits from `src` into the ISR |
| 011 | `out dst, n` | `dst[7:5] n[4:0]` | shift `n` bits out of the OSR to `dst` |
| 100 | `push [iffull] [block]` | `0 iff[6] blk[5] 00000` | push the ISR to the RX FIFO, clear it |
| 100 | `pull [ifempty] [block]` | `1 ife[6] blk[5] 00000` | pull the TX FIFO into the OSR |
| 101 | `mov dst, op src` | `dst[7:5] op[4:3] src[2:0]` | move with optional invert or bit reverse |
| 110 | `irq [clear] [wait] idx` | `0 clr[6] wait[5] idx[4:0]` | set, clear or wait on an interrupt flag |
| 111 | `set dst, data` | `dst[7:5] data[4:0]` | write a 5-bit immediate |

### `jmp` conditions

| cond | mnemonic | condition |
|---|---|---|
| 000 | (always) | true |
| 001 | `!x` | X = 0 |
| 010 | `x--` | X ≠ 0 before the decrement; X is decremented either way |
| 011 | `!y` | Y = 0 |
| 100 | `y--` | Y ≠ 0 before the decrement; Y is decremented either way |
| 101 | `x!=y` | X ≠ Y |
| 110 | `pin` | the `jmpPin` GPIO is high |
| 111 | `!osre` | OSR not empty: bits shifted out so far < pull threshold |

When no jump is taken and the instruction came from program memory, `pc` (the program counter) advances by one, or
returns to `wrapBottom` when `pc = wrapTop`. So a loop costs no instruction. Instructions executed from `out exec`,
`mov exec` or the host don't advance `pc`.

### `wait` sources

| src | mnemonic | waits for |
|---|---|---|
| 00 | `gpio idx` | GPIO `idx` = `pol` |
| 01 | `pin idx` | GPIO `(inBase + idx) mod 32` = `pol` |
| 10 | `irq idx` | flag = `pol`; with `pol = 1` the flag is cleared when the wait ends |
| 11 | reserved | completes immediately |

The flags are interrupt flags that all machines and the host share. In an index, bits 2:0 select one of the eight, and
bit 4 (`rel`) adds the state machine's number to bits 1:0, keeping bit 2.

### `in` sources and `out` destinations

| code | `in` source | `out` destination |
|---|---|---|
| 000 | `pins` | `pins` |
| 001 | `x` | `x` |
| 010 | `y` | `y` |
| 011 | `null` (zeros) | `null` (discard) |
| 100 | reserved (zeros) | `pindirs` |
| 101 | reserved (zeros) | `pc` |
| 110 | `isr` | `isr` (shift count := n) |
| 111 | `osr` | `exec` (run the value as the next instruction) |

`in pins` reads the 32-bit pin view rotated so that `inBase` lands at bit 0. `out pins` and `out pindirs` write
`outCount` bits starting at `outBase`. Shifting right, new ISR bits enter at the top and OSR bits leave from the bottom;
shifting left, the reverse.

Both FIFO transfers can be automatic:

* **Autopush.** If it's enabled and the ISR count after the shift reaches the push threshold, the ISR is pushed and
  cleared. If the RX FIFO is full the `in` stalls before shifting.
* **Autopull.** If it's enabled and the OSR is empty (count at or above the pull threshold) at the start of any
  instruction other than `pull`, the OSR is refilled from the TX FIFO when a word is available. An `out` from an OSR
  that is still empty stalls.

An automatic RX or TX stall sets RXSTALL or TXSTALL, respectively.

### `push` and `pull`

`push iffull` does nothing unless the ISR count has reached the push threshold. On a full RX FIFO, `block` stalls;
without `block` the ISR is dropped and the RXSTALL debug flag set. The ISR is cleared after any completed push.

`pull ifempty` does nothing unless the OSR is empty. With autopull enabled, every `pull` is a no-op while the OSR is
nonempty, so a `pull` with `block` works as a fence: the program only gets past it with data in its OSR. On an empty TX
FIFO, `block` stalls. Without `block` the OSR is loaded from X. The OSR count is cleared after any completed pull.

### `mov`

Sources: `pins`, `x`, `y`, `null`, `crc`, `status`, `isr`, `osr` (codes 000 to 111). Operations: 00 none, 01 invert, 10
bit reverse, 11 reserved (none). Destinations: `pins`, `x`, `y`, `crc`, `exec`, `pc`, `isr`, `osr` (codes 000 to 111).
`mov pins` writes the `out` pin group. Moving to `isr` or `osr` resets its shift count. `status` is all ones when the
selected FIFO level is below `statusN`, else zero. The TX level includes a refill performed at the start of this
instruction, and the RX level includes a host pop earlier in this clock. `crc` is the machine's [CRC
register](#crc-unit). On the RP2040 these two codes are reserved.

### `irq`

`irq clear idx` clears the flag. `irq idx` sets it. `irq wait idx` sets it on the first attempt and then stalls until
something else clears it.

### `set`

Destinations `pins` and `pindirs` write `setCount` bits at `setBase`. `x` and `y` take the zero extended immediate, and
other codes do nothing.

## CRC unit

A CRC is the checksum at the end of most frames, computed bit by bit. Every machine has a 32-bit CRC register beside its
shift registers for it. With `crcIn` set in SHIFTCTRL, every `in` of exactly one bit that completes also clocks that bit
(bit 0 of the source) into the register. With `crcOut` set, every `out` of exactly one bit clocks the bit it shifts out.
Wider shifts and stalled attempts leave the register alone. One step on input bit `b`, with polynomial `P` from the
machine's CRCPOLY register:

* `crcRight` set (reflected CRCs, least significant bit first): `crc := (crc >> 1) ^ (crc[0] ^ b ? P : 0)`, with `P` bit
  reversed into the low bits;
* `crcRight` clear: `crc := (crc << 1) ^ (crc[31] ^ b ? P : 0)`, with `P` and the register aligned to bit 31, so a
  15-bit CRC lives in bits 31..17.

Programs seed and read the register with `mov` (`mov crc, ~null` for all ones, `mov osr, ~crc` to send a CRC with its
final inversion). The host reads and writes it through SMn_CRC. The polynomial is a register, so one unit covers
CRC-16/USB, CRC-5/USB, CRC-15/CAN, CRC-32 (Ethernet), CRC-7 and CRC-16 (SD cards), CRC-8 (SMBus) and CRC-16/MODBUS.
`lean/Corollary/Proofs/Crc.lean` proves the catalog check value of seven of them on the chip model. Restart clears the
register.

## State machine configuration

Every machine has these registers. [REGISTERS.md](REGISTERS.md) has their addresses.

| register | fields |
|---|---|
| CLKDIV | `[15:0]` integer divider; 0 behaves as 1 |
| EXECCTRL | `[4:0]` wrapBottom, `[9:5]` wrapTop, `[14:10]` jmpPin, `[15]` sideEn, `[16]` sidePindir, `[17]` statusSel, `[20:18]` statusN, `[31]` stalled (read only) |
| SHIFTCTRL | `[0]` autopush, `[1]` autopull, `[2]` in shift right, `[3]` out shift right, `[8:4]` push threshold, `[13:9]` pull threshold, `[14]` crcIn, `[15]` crcOut, `[16]` crcRight |
| PINCTRL | `[4:0]` outBase, `[9:5]` setBase, `[14:10]` sidesetBase, `[19:15]` inBase, `[25:20]` outCount, `[28:26]` setCount, `[31:29]` sidesetCount |
| CRCPOLY | `[31:0]` CRC polynomial, reflected or aligned to bit 31 |

Reset values: divider 1, wrap 0..31, both shifts right, set count 5, everything else zero.

## Pins

Programs see 32 virtual GPIOs. Numbers 0..7 are the bidirectional `uio` pins, 8..14 the output only `uo_out[7:1]`,
15..19 the input only `ui_in[7:3]`; 20..31 read zero and ignore writes. Reads of 0..7 and 15..19 come from the pads
through a two-stage synchronizer (two flip-flops in a row, so two clocks of latency), then GPIO_ININV is applied.
Program reads of 8..14 return the raw output register before OUTINV and ININV, without synchronization. The host's
GPIO_IN register reads synchronized output feedback after OUTINV instead, and then applies ININV. So host and programs
read different things for these seven pins.

All machines read the same pin snapshot at the start of a clock. When two machines write the same pin in that clock, the
one with the higher number wins. IRQ updates are forwarded in machine order, so a machine with a higher number can see
the flag update of one with a lower number in the same clock. Output enable inversion (GPIO 0..7), output inversion
(GPIO 0..14) and input inversion (GPIO 0..19 for host reads) for each pin are registers of the chip.

## Compatibility with the RP2040 PIO

Corollary keeps the PIO's instruction encoding. `lean/Corollary/Proofs/Pioasm.lean` proves, evaluated by Lean's kernel,
that Corollary's assembler gives each of 1,499 instructions the word that pioasm 2.3.1 (Raspberry Pi's assembler) gives
it. This conformance table for PIO version 0 has every operand value at delay and side-set 0, every jump, and every
delay and side-set value on `nop`, each in full, not their product. The same file proves that the eleven shipped
programs ported from pico-examples and Pico-PIO-USB assemble to pioasm's words, wrap bounds and side-set directive.
`tools/pio2corollary.py` converts a `.pio` program into a firmware image ([`docs/TUTORIAL.md`](TUTORIAL.md)). All of
that is about instruction words. But a machine isn't an RP2040, and if you port a program you have to know what's
different.

### What is different

* **Clock divider.** Whole numbers only, and zero means 1 here, not 65,536. A disabled machine's divider freezes and
  doesn't continue to run.
* **FIFOs.** They have four words each way and can't be joined.
* **Registers.** The addresses and bit layouts are our own, including how an optional side-set is counted. So translate
  the host's configuration and don't copy RP2040 register values. STATUS_N is three bits and not four, and OUT_STICKY,
  INLINE_OUT_EN and OUT_EN_SEL are absent.
* **Pins.** 20 physical GPIOs, 8 of them bidirectional, and no bypass of the input synchronizer. Input inversion per pin
  is there through GPIO_ININV, as with the RP2040's input override.
* **The way in.** A level at a pad reaches the programs after two clocks. On the RP2040 it takes three, the synchronizer
  and a register stage behind it (3.5.6), or one with INPUT_SYNC_BYPASS. GPIO 8 to 14 have no way in at all here: a
  program that reads them finds the output register itself. So a program sees its own output after one clock on GPIO 8
  to 14 and after three on GPIO 0 to 7, and on the RP2040 after four, or after two with the bypass. A program that reads
  back what it drives, or that samples a fixed number of clocks after an edge that it makes, can behave differently
  here.
* **Side-set** is reapplied on every stalled attempt. The datasheet can be read in two ways: side-set "always takes
  place on the first cycle" (3.2.4), and it "still takes place on cycles where the instruction stalls" (3.5.4). Our
  definition of the RP2040 takes the second sentence at its word, and nobody has checked it on a chip. This matters if
  another machine, or an instruction that the host forces, writes that pin while the instruction is stalled.
* **Reserved words.** `wait` source 11 is a no-op, and the other reserved encodings do what is described above.
  `out exec` and `mov exec` are supported.
* **CRC.** `mov` source 100 and destination 011, reserved on the RP2040, are the CRC register. RP2040 programs never use
  them (the RP2350 later gave destination 011 to `mov pindirs`, which Corollary doesn't have).
* **Interrupt flags.** `irq wait` stalls until the flag is cleared, as on the PIO. There is no `irq` addressing of
  version 1, the RP2350's PIO.
* **Autopush.** When it would meet a full RX FIFO, Corollary stalls before shifting the input and samples it again on
  the next attempt. The RP2040 shifts first and waits to push that saved value.
* **Autopull.** The refill happens at the start of each instruction except `pull`, with at most one FIFO pop per
  execution cycle. Refill and OUT may complete together, where the RP2040 separates them. Corollary doesn't refill
  during a delay.
* **Restart** clears the contents of X, Y and the OSR, which the RP2040 preserves, and also Corollary's CRC. PC, FIFOs,
  divider, configuration and debug flags are preserved unless they are changed separately.
* **Order.** What programs and host see of the pins, and how IRQ flags are forwarded in machine order, is [described
  above](#pins). A host's RX pop is visible to the machine in the same clock, and host writes commit after it
  ([`docs/REGISTERS.md`](REGISTERS.md)).

### What is the same

How much of the PIO's behavior is left after this list? That is a theorem. `lean/Pio/Spec.lean` defines a PIO block of
the RP2040 from its [datasheet](https://datasheets.raspberrypi.com/rp2040/rp2040-datasheet.pdf), clock by clock, with
the registers that a level passes on its way in (`Inlet`). `Pio.every_on_pins` compares it with Corollary's netlists, on
the pins on every clock and for a host that reads its RX FIFOs. The program has to meet four conditions:

* autopush and autopull are off;
* every word is one that the datasheet gives a meaning;
* none runs data as an instruction (`out exec`, `mov exec`);
* either only one machine is on, or no word waits for an IRQ flag or clears one.

The configuration has to be one that Corollary has: a whole clock divider that isn't 0, no joined FIFOs, STATUS_N at
most 7, SET_COUNT at most 5 and OUT_COUNT at most 32, as in the datasheet. The host may write to the FIFOs and the IRQ
flags and read the RX FIFOs at any time, but it may not force an instruction. (What it gets from an empty RX FIFO is
undefined in the datasheet, and the theorem leaves it open. Corollary returns 0.) For all of these programs the datasheet's
rules say what the RP2040 does on every clock, with the synchronizers on or bypassed. Corollary does the same if the run
is `steady`: whenever an instruction looks at a pin, the RP2040 finds there the level that Corollary finds, although the
two levels aren't from the same clock. On GPIO 0 to 7 and 15 to 19 the one of the RP2040 is one clock older, or one
clock younger with the bypass. On GPIO 8 to 14, where Corollary reads the output register itself, it is three clocks
older, or one with the bypass. What a program puts on such a pin comes back to it after one clock here, and after four
or two there.

This last condition is about the run, and it can't be dropped: `readback_on_pins` is a program of four instructions that
meets all the others and reads its own output on GPIO 8. The host gets 1 from Corollary and would get 0 from the RP2040.
For two kinds of programs there is nothing left to check:

* a program that looks at no pin does on Corollary what it does on the RP2040 (`Pio.blind_on_pins`);
* a program that looks only at pins that it never drives does on Corollary what it does on an RP2040 whose inputs change
  one clock earlier (`Pio.inputs_on_pins`). That's for every waveform on the inputs, if the synchronizers of these pins
  are on in the RP2040 and not bypassed. Of the five shipped images that meet the four conditions, `uart_tx`, `uart_rx`,
  `usb_edge` and `edges` are of this kind (`Pio.shipped_listens`). The fifth, `spi_target`, takes in all GPIOs at once
  with `mov isr, ::pins`.

### Where the two really differ

Programs outside of the four conditions are covered as long as their run is steady and avoids a few cases
(`Pio.calm_on_pins`, `Pio.prompt_on_pins`). `lean/Pio/Differences.lean` shows that the two really differ there, with one
small program for each case, evaluated by Lean's kernel:

* an `out` that waits for a word under autopull runs in the first clock in which the word is there, where the RP2040
  fills the OSR in that clock and shifts in the next one (`differs_autopull`);
* an `in` that has to wait for room in the RX FIFO under autopush takes its sample when there is room, and the RP2040
  keeps what it saw at first (`differs_autopush`);
* machine 1 sees an IRQ flag in the clock in which machine 0 raises it, and on the RP2040 one clock later
  (`differs_irq`);
* when one machine raises a flag in the clock in which another one clears it, the last machine wins here, while on the
  RP2040 raising wins (`differs_clear`);
* the RP2040 moves the first word under autopull on to the OSR during a delay and then has room for a fifth one.
  Corollary fills the OSR when the next instruction starts, so a fifth word is lost (`differs_room`);
* a clock divider of 0 is 1 here and 65,536 there (`differs_divider`);
* a program that reads back its own output sees it after another number of clocks (`differs_readback`);
* a program that samples an input in every clock sees an edge one clock earlier than on the RP2040, or one clock later
  than with the bypass (`differs_input`).

### Is our definition of the RP2040 right?

The definition is ours, so `tools/pio_spec/` runs it next to an emulator that somebody else wrote. With autopush and
autopull off, the two agree in every one of 960 clocks on all 688 programs that the emulator can judge. That is one run
for each program. Compared on every clock are seven output pins, X, Y, ISR, OSR, the level of the RX FIFO, the program
counter and the delay that is left, and at the end the received words. Both get the same levels at their machines there,
so that run says nothing about the way in. And there are things that the theorem doesn't take from the datasheet,
because they aren't in it, or not in one reading only:

* in which order the host and the machines act within one clock. We took Corollary's order;
* how the RP2040 is loaded. Corollary is loaded over SPI from reset. The RP2040 of the theorem begins with its program,
  its configuration and the same words in its TX FIFOs. Its dividers begin to count in the clock in which the machines
  are switched on, and until then its outputs are at their first levels;
* GPIO 8 to 14 are always driven here. On an RP2040 that takes a pin direction or an output enable override;
* where the text can be read in more than one way, the head of `lean/Pio/Spec.lean` says which way we read it. Nobody
  has compared the definition with an RP2040 on a desk.

### The assembler

Corollary's assembler rejects empty or oversized programs, duplicate or unresolved labels, invalid bit counts and
operands, and side-set/delay fields that exceed their configured widths. Raw instruction words still all have a meaning,
including those that the assembler doesn't emit. It treats two things differently from pioasm: pioasm accepts
`in status, n`, a source that the RP2040 reserves, and Corollary's assembler gives it the same word (the machine shifts
in zeros). And pioasm accepts `.side_set 0 opt` with `side 0`, where Corollary's assembler rejects a side-set value of
width zero.

## Relocation

A program is assembled from address 0 and can be loaded higher, so that several fit into the memory. For that the loader
adds the origin to the target of every `jmp` and to the wrap bounds, as the RP2040's SDK does. That is enough unless the
program loads its program counter from data (`out pc`, `mov pc`), where the value is an absolute address the loader
can't see. `tick_moved` in `lean/Corollary/Proofs/Relocate.lean` proves it for one execution cycle of any program, and
every firmware image carries `"relocatable"`, computed from its words. A `jmp` that arrives as data through `out exec`,
`mov exec` or the host keeps its absolute target, so such data must be built for the origin in use. Of the shipped
programs only `usb_tx` is tied to its origin.
