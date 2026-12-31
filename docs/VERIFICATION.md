# Verification

When I say “verified”, the first question I’d ask is “which part?” A proof about a program, a simulation of the Verilog and a timing check on the layout answer different questions. The table below separates them. The [issue log](ISSUES.md) tracks what the reviews caught.

I started with a model of the chip in Lean 4. Lean’s kernel checks the proofs about that model. Here’s how those proofs connect to the hardware.

| question | how we answer it | what came out |
|---|---|---|
| Does a program do its job? | theorems about the model | 619 theorems |
| Does the Verilog do what the model does? | a theorem about the netlists (lists of registers, operations and wires) that Yosys makes of it, and both side by side in simulation | 681 theorems, with every shipped program from the SPI pins; 32 scenarios with 642,943 clocks |
| Is the layout still that Verilog, and is it in time? | a comparison of the two circuits, and the scenarios with the delays of its gates and wires | 7,894 of 7,894 comparisons are equal, and no output differs in the 32 scenarios |
| What would these checks miss? | 5,110 random faults, planted one at a time | the scenarios find 62 % of the ones that change something, and all checks together find all |
| What about programs that aren't ours? | theorems about drawings of waveforms and about PIO programs in general | 361 and 225 theorems, and 1,396 of 1,415 programs from GitHub have one of their own |

## What exactly is claimed

Start with the quantifiers. A proof for every possible byte can still cover just one transaction.

* **Arbitrary lengths.** `uart_tx_stream` covers UART transmission at every clock divider. `pins_crc_stream` covers the RTL’s CRC-32 for any list of bytes at divider 1.
* **All words, all configurations or all programs:** a few. They are about the instruction set bijection (every 16-bit
  word is one instruction and the other way around), the register layouts, relocation of one execution cycle (a program
  that sits further up in the memory), and the table of instructions of pioasm, the RP2040's assembler.
* **One transaction:** every other protocol theorem. These are finite: they run on the chip model, from the loaded chip,
  at the dividers and over the domain that the row in the table below states.
* **The Verilog does what the model does,** from reset on, as Yosys reads it. That's proved for every output signal but
  MISO, and the model gets the register operations that the Verilog's own SPI port decodes. For a session without a read
  of GPIO_IN it's proved on MISO too, in the one SPI frame that the proof fixes (326 clocks, with SCK low for four
  clocks and high for four). At least one theorem for each shipped program holds for the RTL from its SPI pins
  ([`docs/RTL_PROOF.md`](RTL_PROOF.md)).

And two things aren't theorems in Lean. The RTL is also compared with the model in simulation, and those comparisons are
samples. The netlist of the layout is compared with the Verilog by Yosys and ABC, for all states ("The netlist of the
layout" below).

Two libraries go beyond the shipped programs:

* `lean/Wave/` proves of a program that the netlists show a given drawing, for every payload and every input that fits
  it.
* `lean/Pio/` is about PIO programs, those for the programmable I/O of the RP2040, the chip on a Raspberry Pi Pico. It
  proves that the netlists do what the RP2040's datasheet says, for every PIO program that meets conditions which can be
  read off its words and its configuration. There is one exception, and it's about the run: whenever an instruction
  looks at a pin, both chips have to see the same level there. (A level takes another number of clocks on its way into
  the RP2040.)

"Drawings and PIO programs in general" below has the statements and their limits.

## How it is checked

We wrote the chip in Lean first, its instruction set and what it does in one clock, and the Verilog behind the SPI port
is a transcription of that. A theorem says that it does the same: from reset, for every sequence of input pins, the
netlists that Yosys makes of `src/` have the model's level on 23 of the 24 output signals in every clock. The model gets
the register operations that the SPI port decodes from those pins, and the port has theorems of its own, on what a frame
writes and on what a host reads on MISO, the 24th signal.

So what a program does on the wire is a question about the model. Lean's kernel, the part of Lean that checks proofs,
answers it by evaluating the model, up to 65,536 copies of it at once, packed into big natural numbers. Then the theorem
about the pins follows. That's also where the name comes from: a corollary is what follows from a theorem already
proved.

In simulation the Verilog runs in lockstep with the model, clock by clock, in 32 scenarios, and so does the netlist
after layout, also [with the delays of its cells and wires](../tools/netlist/README.md). Random scenarios come on top.

What are these checks worth? We planted 5,110 random faults in the circuit, one at a time, and 4,744 of them change
something. The 32 scenarios find 2,964 of these, 62 %. Another 87 are changed reset values, one clock from random states
finds 1,665, and the last 28 only show in a comparison of the circuits for all states. (Some of these states are ones
that the chip can't get into.) The comparison also shows that the other 366 change nothing. That's why there is a proof
about the Verilog, and why the netlist of the layout is [compared with it](../tools/netlist/README.md): 7,894 of 7,894
comparisons are equal.

The whole flow in one diagram:

```
 lean/Corollary: instruction set, SM.tick (one execution cycle), ChipState.step (one clock),
                 assembler, programs, peers
     |
     |  theorems, checked by `lake build`            trusted: Lean's kernel
     |  (bijection, layouts, protocol runs,
     |   UART streams, pioasm words, axiom check)
     |
     |  lake exe corollary emit
     v
 firmware/*.json         scenarios/*.json, *.trace.json
 (words, registers)      (host operations with their clocks, golden trace)
     |                        |
     |                        |  cocotb, through the SPI port     these runs are samples; that
     |                        v                                   src/*.sv does what the model does
     |                   src/*.sv, then the routed netlist        (MISO in one SPI frame, if no read of
     |                   pads compared on every clock,            the session is of GPIO_IN) is proved in
     v                   host registers whenever they are read    lean/Rtl, trusting how Yosys reads it
 host/corollary_host.py                                           and bv_decide's certificate checker
 (demo board, MicroPython)    lake exe corollary fuzz, lake exe corollary tick: random scenarios and
                              single clocks from the same model, generated per run
```

## Verification summary

The counts first:

* 619 theorems are written in the Lean sources of the model. 222 of them are about the packed evaluator that the
  protocol proofs run on ("How the kernel runs the chip" below), and 11 are rows of the pioasm table.
* 681 are in the sources of the RTL proof.
* 361 are in the library about drawings.
* 225 are in the one about PIO programs in general.

Of the ones about the model, one covers runs of any length (`uart_tx_stream`). A few cover all programs or all words
(the bijection, the layouts, `tick_moved`, the pioasm instruction table). The protocol theorems are finite: one
transaction from the loaded chip, at the dividers and over the domains in the table below.

1. **Lean model** (`lean/`).
   * The bijection between words and instructions and the round trips of the register layouts, checked by the kernel.
   * 84 theorems that run the whole chip model, host writes and environment (the devices on the other end of the wires)
     included. Lean's kernel evaluates every run. None uses `native_decide`, which would trust compiled code.
     `lean/Corollary/Lanes` makes that affordable: it steps up to 65,536 copies of the chip at once, packed into natural
     numbers that the kernel adds, shifts and masks in one operation, and proves that every copy follows the chip model.
   * `uart_tx_stream`: the UART transmitter sends any nonempty list of bytes as back to back 8N1 frames (a start bit,
     eight data bits, no parity, a stop bit), for every clock divider from 1 to 65,535. The host has to write each byte
     before it is pulled, and never into a full FIFO. The run starts from the chip with the program loaded and the
     divider written. (That's the same chip the loader gives, proved for dividers 1 and 3.) The proof is by induction
     over the bytes, from a fact about one frame that the kernel evaluates for all 256 bytes. It doesn't cover idle
     gaps, the receiver or any other program.
   * The pioasm theorems (`lean/Corollary/Proofs/Pioasm.lean`), checked by the kernel.
   * An axiom check that is part of the build (`lean/Corollary/Axioms.lean`): it walks every theorem and fails if one
     depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, such as the one a `native_decide`
     leaves. It prints the count: 619 theorems in 77 modules.
   * All 1,888 written theorems are also accepted by the two kernels of AnTT, another proof assistant and a research
     preview. Its translator, which we patched, writes them out again first. 377 of them have certificates of
     `bv_decide` as axioms, as in Lean, and 187 have another Lean proof of at least one step. [`docs/ANTT.md`](ANTT.md)
     says what this adds and what it doesn't.

2. **The RTL, by proof** (`lean/Rtl/`). [`docs/RTL_PROOF.md`](RTL_PROOF.md) has the statements and what they leave out.
   * `full_run_reset`: from reset, for every sequence of input pins, 23 of the 24 output signals of the netlists that
     Yosys makes of `src/` are the model's in every clock, with the register operations that the SPI port decodes from
     those pins. The 24th is MISO.
   * `frame_eq`: a write frame is one register write. The frame is one fixed waveform of 326 clocks: CS_n falls, three
     clocks later 40 bits begin, each with SCK low for four clocks and high for four, and CS_n rises in the clock in
     which SCK falls for the last time. ([`docs/RTL_PROOF.md`](RTL_PROOF.md) has it as a table.)
   * `session_run`: a session is such write and read frames with rests between them, in any order. For each read the
     host sees on MISO, in the clocks in which SCK rises, the word that the model returns, provided no read of the
     session is of GPIO_IN.
   * Every shipped program has at least one theorem that starts at reset, loads it through SCK, MOSI and CS_n, and holds
     for all 256 values of a byte, for 4,096 waveforms (`edges`) or for every list of bytes (`crc_stream`). For the
     programs that receive, the host then reads the words on MISO. In two of these reads the program isn't the shipped
     image: what the SPI controller and JTAG receive in a loopback is read at divider 2, because at divider 1, as
     shipped, the loopback fails for some bytes. `emitted` states that the images are the ones that `corollary emit`
     writes to `firmware/`, except in the theorems whose names end in a divider. The controllers that talk to the SPI
     target and that the I2C sniffer listens to run at dividers of their own.
   * An axiom check of its own walks every theorem of these 92 modules, the 681 that the sources name and 3,618 more
     that Lean generates. The steps about the netlists use `bv_decide`. It hands a question about bits to a SAT solver,
     a program that searches for a counterexample. When there is none the solver writes a certificate, compiled code
     checks it, and that leaves one axiom for each of 258 certificates. The check accepts and counts those, and fails
     the build on any other axiom beyond the three of Lean's logic. No theorem uses `native_decide`.
   * Three things are outside the proof: what the port makes of any other SPI waveform (another SCK period or duty
     cycle, for example), the time between clock edges, and the netlist after synthesis. (Other tools compare the
     netlist with the Verilog, see item 4.)

3. **RTL against the model** (`test/`).
   * `lake exe corollary emit` runs every scenario on the model and writes the host operations and the golden trace,
     what every pin should do in every clock. The test harness (in cocotb, a library for tests of Verilog in Python)
     replays them on the RTL through the real SPI port: 32 scenarios, 642,943 clocks. Six of the scenarios are random
     programs and configurations, and six are directed corner cases. The pads are compared on every clock, and each host
     register when the scenario reads it.
   * Random scenarios that aren't committed: `lake exe corollary fuzz` writes wide random scenarios (131 host operations
     on every writable register, pin groups on all 20 pins) and the harness replays them. Seeds 1 to 320 pass on the
     RTL.
   * One clock at a time: `lake exe corollary tick` draws a random machine state, configuration, instruction, FIFO
     contents, pins and host operation and writes what the model's clock function gives. `test/tick` loads the state
     into `corollary_sm`, clocks once and compares every register and output. 2,000,000 vectors agree.
   * Coverage of `src/` under the committed tests, measured with Verilator in December on the sources as they are: every
     statement, 103 of 104 branches, 167 of 170 condition terms, 78 % of the signal bits toggled. With 40 wide seeds
     added it's every branch, 169 of 170 terms and 92 %.
   * The same measured before scenario `slot3` was added, on an RTL version since reverted ("In simulation" below):
     every statement, 105 of 106 branches, 170 of 177 terms, 80 %. With the 40 wide seeds: every branch, 172 of 177
     terms, 94 %.
   * A check of the checks: of twelve bugs that we put into copies of `corollary_sm.sv`, the committed scenarios find
     eight and the one-clock test all twelve with 20,000 vectors.
   * Nine more cocotb tests run the Python driver on the RTL, five of them with its bit-banged SPI transaction and the
     scripts of `examples/` unchanged.
   * These runs count clocks and don't know about time: the cocotb clocks are 20 ns and 40 ns whatever the protocol.
     That the logic meets 25 MHz comes from static timing analysis of the layout, which adds up the delays along each
     path.
4. **Gate level and layout.** The same harness runs on the routed netlist, and the layout goes through the Tiny Tapeout
   precheck, including the full KLayout DRC (design rule check) of the process. [`docs/RESULTS.md`](RESULTS.md) has the
   result of each build. Three more results are about the netlist that GitHub built from today's `src/`
   (`tools/netlist/`, "The netlist of the layout" below).
   * It is still the circuit of the Verilog. Yosys and ABC compare the two register by register, and 7,894 of 7,894
     comparisons are equal for all values of the registers and the inputs.
   * All 32 scenarios run on it with the delays of its cells and wires, at the slow and at the fast corner (the slowest
     and the fastest silicon, voltage and temperature that the library has numbers for). No output differs from the
     model in any of 642,943 clocks, and all 6,976 bits that the host reads are right. The last change of an output
     comes 4.6 ns after the clock edge at the slow corner, in a clock of 40 ns.
   * 5,110 random faults, planted one at a time, say what each kind of check is worth. Of the 4,744 that change
     something in some state the scenarios find 2,964 (62 %), 87 more are changed reset values, one clock from random
     states finds 1,665, and the last 28 need a comparison of the circuits for all states. It also shows that the other
     366 change nothing.
5. **Drawings and PIO programs in general** (`lean/Wave/`, `lean/Pio/`).
   * `Drawing.on_pins`: from reset and over the SPI pins, the netlists show a given drawing. That's for every payload,
     every waveform that fits its input lines and every length of its breaks, if one evaluation of the drawing with its
     program succeeds. (All inputs are high until the machine is on.) The evaluation is one run for each bit that is
     open and one more, because runs that take the same path add up over GF(2), that is, bit by bit with XOR.
   * `Drawing.frames_on_pins`: the same drawing again and again, for programs that take one word for a frame, at a
     `pull` that changes no pin. It needs one more evaluation. If that succeeds, the host may write any number of words,
     each with a payload, at any times once the machine is on, and each word gives the drawing. Breaks, if it has any,
     are at their shortest. The inputs have to be high until the machine is on and fit the drawing in each frame. The
     pins rest in between, and what the host reads are the words that came in, in order, as long as the debug flags of
     the machine stay clear.
     * All of this is for as long as the session lasts. The session may end when the program waits for its next word,
       and that can be before the last drawing is over. Of the last LIN header the theorem has at least 281 of the 313
       clocks, and all 313 if the host goes on for 32 clocks more.
     * If the next word is there before the drawing is over, the next frame may begin early and cut off the end of the
       drawing. This theorem has the drawing up to there, and doesn't say what is lost.
     * `Piece.repeats` (`lean/Wave/Meets.lean`) says it, and it's the theorem in the files of the tool. It has one more
       check of the columns of the drawing, and it uses that a word takes 326 clocks over SPI. Then all that the next
       frame can cut off are clocks at the end in which every output is at rest, and only a long frame can be cut.
     * The files of the tool say how many clocks of a frame are over at least before the next one can move a pin. For 12
       of the 14 examples that have this theorem it's all of them, for the UART at 115,200 baud 2,853 of 3,039 and for
       `ws2812` 593 of 601.
   * `Drawing.fed_on_pins`: the same drawing again and again without a gap, for every host that keeps up. That means
     that no word is late, and none is written before the TX FIFO has room for it. It holds for any number of words, and
     that none of them is lost is proved and not a premise. `Drawing.gapless_on_pins` is about one such host, which
     sends a word every `T` clocks, where `T` is the number of clocks after which the program is back at its `pull`.
   * `Player.every_waveform`: for every waveform on one pin, of any length, with its edges on a grid of 11 clocks, there
     are words with which a program of six instructions plays it from reset, level after level.
     `Player.every_waveform_eight` is the same for eight pins at once with 88 clocks for a level. The host has worked
     out the levels itself, and it sends a word every 352 clocks. `Player.every_waveform_fed` and
     `every_waveform_eight_fed` say which words these are, and that every host that keeps up will do.
   * `hears_on_pins`: the same for programs that wait for their wires. It takes a list of drawings with one evaluation
     for each, and then the wires may show any sequence of them, one right after the other, each with another payload
     and with breaks of another length. The outputs are as drawn and the host reads the words in order, if the words
     that go out are written in time and the debug flags stay clear. (Here too all inputs are high until the machine is
     on.) `uart_rx_stream` is the shipped UART receiver at divider 1, with any number of bytes.
   * `only_when_called`: a device on a serial line that answers the byte `0x48` with a byte of its host and keeps TX
     high after the other 255. It holds for every sequence of bytes in which the host has the next answer ready when a
     call begins. (A call takes 162 clocks and the host needs 326 for a word, so after a full FIFO that is six calls in
     a row, or any number of them with enough other bytes or pauses in between.) While it answers it doesn't listen.
     What such a device does depends on what it hears, so it is no drawing, but it is a list of ten
     (`lean/Wave/Address.lean`). `draw hear` writes this kind of theorem for a `.pio` program of your own and a file of
     drawings, if the program follows them.
   * `Drawing.arrives`: two chips on the wires of one drawing, one sends and one listens. Every payload bit that the one
     host sends is in the word that the other host finds, in the place that the theorem names. The two words need not be
     equal: for the UART, `0x00000001` goes out and `0x01000000` comes in. Both chips start from reset and run on one
     clock, the wires are ideal and have pull-ups, and the sender is switched on in the same clock as the listener or
     any number of clocks later. The word is the one in the RX FIFO when the drawing is over. Reading it over SPI is
     `pins_read`. `draw link` writes both programs and this theorem for 15 of the 22 drawings that it was given: 10 of
     the 17 examples and all five from a test of Jane Street's ([`tools/draw/LINK.md`](../tools/draw/LINK.md)). For
     three of the examples it had to set a line low that the drawing leaves open in its first column.
   * `Drawing.arrives_apart`: the same for two chips with a clock of their own. All that is assumed about the two clocks
     is how far they drift apart (`Drift`): in every stretch in which the listener does `j` clocks, the sender does more
     than `a / c * j - 1` and fewer than `b / c * j + 1`. Two steady clocks of the same or of another speed in this
     range meet that (`Drift.steady`). It also assumes two things about the start. The listener is switched on at least
     `lead` of its clocks before the sender (`lead` is one in all of these files), and when the sender is switched on it
     hasn't come to its first edge yet. For 11 of the 15 drawings `draw link` finds such a range, from 0.5 % in both
     directions for WS2812 to 5.8 % for one of the UART pictures. In the theorem an input takes the old level or the new
     one when a wire changes just as the clock ticks. What a flip-flop really does then is outside of it.
     `tools/draw/simulate_link.py` runs the same pairs of programs in Icarus, with two copies of the Verilog and two
     clocks: no wrong word in 660 rounds within these ranges. Outside of them it finds the first ones 0.1 to 1.4
     percentage points away on the nearer side and 0.1 to 4.5 on the other one, with random words and phases
     (`tools/draw/links_simulated.tsv`).
   * 13 drawings that nobody made for this chip: they come from the waveforms that a test of Jane Street's UART prints,
     and each of them has a program and a theorem (`tools/draw/hardcaml/`). 12 of them also have one about any number of
     frames. (For 11 of these it's the host that decides when the next one comes, and such a frame can end early as
     above.)
   * The program of `Player.every_waveform_eight` plays the signals of one bit in such pictures as they are. Jane Street
     has 28 public repositories with Hardcaml in their name, and 14 of them have pictures, 350 in 91 files. 95 of these
     can't be played: 44 have no signal of one bit besides their clocks, 18 are printed too small, 17 have more than
     eight such signals, and 16 have an X or a Z in one. We have played the other 255, with 750 signals and 3,078 steps.
     In the simulated Verilog none of the 270,864 clocks differs, and the pins, printed as Hardcaml prints them, are the
     text in the test. The clocks and the buses of a picture aren't played and not compared.
   * 60 diagrams that other people have drawn in WaveDrom, picked from GitHub at random. 12 are too big for the tool:
     seven need more than the 32 bits of one word, and five have more than 15 lines. 24 of the other 48 have a program
     and a theorem, 18 by the rules that were written down before the first run and six by two rules that we added later
     (`tools/draw/wavedrom/`). For one of the other 24 the tool gave no answer in 900 seconds. A bus that is drawn as
     one line is one wire here.
   * `Pio.every_on_pins`: the netlists do what the RP2040's datasheet says, for every PIO program that meets the
     conditions of the theorem. Two variants are for other programs. For programs that look at no pin
     (`Pio.blind_on_pins`) or only at inputs (`Pio.inputs_on_pins`) there are theorems that say what is left of the
     condition on the run. And small programs show each of the eight cases in which Corollary and the RP2040 differ.
     ([`docs/ISA.md`](ISA.md) has all of them.)
   * `Pio.every_on_pins` is applied to other people's programs one by one: 1,396 of the 1,415 from GitHub that
     `tools/pio2corollary.py` accepts have a theorem of their own, 529 of them without a condition on the run
     ([`tools/pio_random/README.md`](../tools/pio_random/README.md)). No real RP2040 was compared.
   * The planner that looks for a program isn't trusted, and nothing is claimed for it. (It often finds none.) Two
     things do rest on people. Whether a drawing is the right one for a protocol is for a reader to judge. And that the
     RP2040 does what `lean/Pio/Spec.lean` says rests on our reading of its datasheet and on the comparison with an
     emulator.
   * For the 44 drawings of sigrok's list that have a theorem there is a second opinion: sigrok's own decoders read 41
     of them ([`tools/draw/SIGROK.md`](../tools/draw/SIGROK.md)). For 100 random values of the letters the decoder
     prints what we have written down for this drawing, each kind of message in the right order, and none of the
     warnings that are ruled out for it. 29 of the 41 were played as drawn. For the other 12 something was put around
     the drawing, it was repeated, or some values were left out.
   * Both libraries have the axiom check of the RTL proof at their end.

Nothing has run on silicon, an FPGA or a demo board. The trust boundaries (Yosys's reading of the RTL and the compiled
checker behind `bv_decide`, the environments existing in Lean and in Python, pioasm's output as recorded) are listed one
by one under "Trust list".

## Layer 1: the Lean model (`lean/`)

`lean/Corollary/ISA.lean` defines the instruction syntax, a total decoder and an encoder, and
`lean/Corollary/Proofs/Isa.lean` proves

* `encode_decode : ∀ w, encode (decode w) = w` on all 65,536 words, and
* `decode_encode : ∀ i, decode (encode i) = i` on all instructions,

so words and typed instructions correspond one to one (a bijection). Both are decided by the kernel alone
(`decide +kernel`, one check per opcode) and depend on no axiom beyond `propext` and `Quot.sound`. The two `mov` codes
the RP2040 reserves are the CRC register's, so the bijection covers them like every other instruction.

`lean/Corollary/Config.lean` defines the register layouts and proves that packing then unpacking recovers every
configuration (`ShiftCtrl.ofWord_toWord`, `ExecCtrl.ofWord_toWord`, `PinCtrl.ofWord_toWord`, `clkdivOfWord_toWord`).
These use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no native evaluation.

`lean/Corollary/SM.lean` says what a state machine does, one execution cycle as a pure function, with the CRC step
(`crcStep`, `crcFeed`) next to the shifts that clock it. `lean/Corollary/Chip.lean` adds clock dividers, the shared pin
and interrupt registers, the two-stage input synchronizer, input inversion and the host register file.
`lean/Corollary/Asm.lean` is the assembler and `lean/Corollary/Programs.lean` the `Firmware` record: program,
configuration, init instructions, optional initialization PINCTRL, pin inversions, origin and entry point. A firmware
can be loaded above another one (`Firmware.at` moves its jump targets and wrap bounds), so the machines can run
different programs at the same time.

Each protocol has one module in `lean/Corollary/Programs/`. It has the program, its configuration, the encoder or
decoder on the side of the host, and any model of a peer that the theorems run it against:

* UART
* SPI: both phases and the target
* I2C: both controllers and the model of the target
* the I2C sniffer and the edge timer
* the NEC receiver (infrared remote controls)
* PS/2, JTAG and WS2812
* CAN: the CRC-15 and stuffing encoder, a receiver model and an acknowledging node
* SWD, with its target model
* USB: the transmitter, Pico-PIO-USB's receiver and the packet encoder that specifies them
* CRC: the streaming program and seven catalog CRCs

### Protocol theorems

The theorems in `lean/Corollary/Proofs/` state properties of protocol runs. They are of three kinds, and the table marks
the second and third:

* runs of the whole chip model over a finite domain, evaluated by Lean's kernel ("How the kernel runs the chip" below).
  Unless a row says otherwise the domain is every 8-bit value, one transaction per value from the loaded chip, the state
  that the loader's register writes make of the reset state;
* **codec**: properties of the reference functions on the side of the host (encoders, CRC functions), with no chip in
  the statement;
* **example**: one input, not a quantified statement.

| theorem | statement |
|---|---|
| `uart_tx_frame_div1`, `uart_tx_frame_div3` | the transmitter drives `8d + 1` idle clocks, then a correct 8N1 frame at `8d` clocks per bit, then 16 idle clocks |
| `uart_tx_stream` | for every clock divider `d` from 1 to 65,535: starting with the first byte in the TX FIFO, with the host writing further bytes to the FIFO in any clocks such that each byte is there when the transmitter pulls it and the FIFO is never written while full, the TX pin carries the bytes, any number of them, as back to back 8N1 frames, then stays high. Proved by induction over the byte list from a per byte fact the kernel decides; no `native_decide` |
| `uart_tx_frame` | `uart_tx_frame_div1` and `_div3` for every idle tail: the case of no further bytes. `lean/KernelProofs.lean` restates the two original theorems as instances |
| `uart_tx_paced` | a host that writes one byte per frame time meets the premise of `uart_tx_stream` for every list of bytes, at every divider |
| `uart_rx_decodes_nominal` | at divider 3, a frame at 24 clocks per bit is received as exactly one word |
| `uart_rx_decodes_fast`, `uart_rx_decodes_slow` | the same at 23 and 25 clocks per bit |
| `uart_rx_decodes_div1` | the same at divider 1, the setting of the shipped image, at 8 clocks per bit. Nothing is stated about a faster or slower sender there |
| `uart_rx_rejects_bad_stop` | a frame with a low stop bit yields no word and raises interrupt 5 |
| `uart_full_duplex` | transmitter and receiver at once, the receiver loaded above the transmitter, a frame arriving three bits into the transmitted one: TX carries the same trace as when the transmitter runs alone, and the receiver delivers the arriving byte, which is the sent byte rotated left by one bit (one pairing per byte) |
| `spi_loopback_word_div3` | the looped back word is received once with the divider at 3 |
| `spi_loopback_div1_fails` | **example**: the byte 0x01 fails at divider 1; this doesn't assert failure for every byte |
| `spi_modes_mosi_bits` | at divider 2, in each of the four modes (`spi_cpha0` or `spi_cpha1`, SCK inverted at the pad for CPOL 1), MOSI at the sampling edges of the pad SCK (leading for CPHA 0, trailing for CPHA 1) is the word, MSB first, eight edges, and SCK rests at the CPOL level before and after |
| `spi_modes_loopback` | in each of the four modes the looped back word is received once (divider 2) |
| `spi_selected_div1` | the controller at divider 1, the setting of the shipped images, in each of the four modes, after the host has pulled CS_n low, with MISO wired to MOSI: in every clock CS_n is driven low, MOSI and SCK are driven and MISO isn't, MOSI at the eight sampling edges of SCK is the word, MSB first, and SCK is at the CPOL level in the first and in the last clock. It says nothing about what is received |
| `spi_link_exchange` | the controller on machine 0 at divider 4 and the target on machine 1, wired to each other, chip select driven by the host through the controller's `set pins`: for every byte `a` the controller sends, with the target sending `a` rotated left by one bit, the target receives `a`, the controller receives the target's byte, and after CS_n goes high the target waits for the next selection with MISO released (one pairing per byte, not all 65,536 pairs) |
| `spi_link_miso` | in the same runs MISO at the rising edges of SCK is the target's byte, MSB first, and MISO changes only while SCK is low |
| `i2c_write_delivers` | pico-examples program, divider 1: START, address, byte, STOP delivers `[address, byte]` to the target, and at the end no NAK flag is up; SCL is low for at least 15 clocks and high for at least 16 |
| `i2c_read_receives` | the same for a read: `[address echo, byte]` in the RX FIFO |
| `i2c_write_delivers_div2`, `i2c_read_receives_div2` | the same at divider 2, 390.6 kHz from 25 MHz, and SCL is never low for less than 30 clocks or high for less than 32 (1.2 and 1.28 µs; the low time is under the fast mode minimum of 1.3 µs) |
| `i2c_write_delivers_div3`, `i2c_read_receives_div3` | the same at divider 3, 260.4 kHz, with SCL low for at least 45 clocks and high for at least 48 (1.8 and 1.92 µs, inside the fast mode minimums) |
| `i2c_write_delivers_div8`, `i2c_read_receives_div8` | the same at divider 8, 97.7 kHz, with SCL low for at least 120 clocks and high for at least 128 (4.8 and 5.12 µs, inside the standard mode minimums) |
| `i2c_timing_div3` | pico-examples program, two transfers back to back with a repeated START, fed by the fastest possible host: 1.8 µs low, 1.92 µs high, 1.2 µs START hold, START setup and STOP setup, 1.68 µs bus free, 0.96 µs data setup, inside fast mode |
| `i2c_timing_div8_short` | **example** (one byte value): at divider 8 with one table entry per level of START and STOP, as the pico-examples C driver sends them, START hold, START setup and STOP setup are 3.2 µs and the bus free time 4.48 µs, under the standard mode minimums of 4.0, 4.7, 4.0 and 4.7 µs |
| `i2c_timing_div8` | at divider 8 with every level of START and STOP held for two table entries: 4.8 µs low, 5.12 µs high, 6.4 µs START hold, START setup and STOP setup, 7.68 µs bus free, 2.56 µs data setup, inside standard mode |
| `i2c_fast_write_delivers_div2`, `i2c_fast_read_receives_div2` | `i2c_fast` at divider 2, 390.6 kHz: every byte is written and read, SCL is low for at least 36 clocks (1.44 µs) and high for at least 28 (1.12 µs) |
| `i2c_fast_timing_div2` | `i2c_fast` at divider 2, two transfers with a repeated START, fastest host, two table entries of free bus after a STOP: START hold, START setup and STOP setup 0.8 µs, bus free 1.92 µs, data setup 0.64 µs, all inside fast mode (with one entry of free bus the bus free time is 1.12 µs) |
| `i2c_fast_timing_div8` | `i2c_fast` at divider 8, two table entries per level: 5.76 µs low, 4.48 µs high, 6.4 µs START hold, START setup and STOP setup, 7.68 µs bus free, 2.56 µs data setup, inside standard mode |
| `i2c_sniff_write`, `i2c_sniff_read`, `i2c_sniff_restart` | `i2c_fast` on machine 1 and the sniffer on machine 0 on the same pins: a write is reported as the address byte acknowledged, the data byte acknowledged, STOP; a read as the address, the byte not acknowledged, STOP; a repeated START as a marker between the bytes it separates; and the transfer is the same as without the sniffer |
| `edges_reports` | the edge timer at divider 1 on a pin that goes low for `4 + a` clocks, high for `4 + b`, low for 20, for every `a` and `b` below 64 (4,096 waveforms): the four words name the four levels in order, and the edge times rebuilt from them are 5 or 6 clocks after the true ones |
| `nec_rx_decodes`, `nec_rx_decodes_fast`, `nec_rx_decodes_slow` | the NEC receiver at divider 4, one frame per command byte with the address the command rotated by three bits (256 of the 65,536 address and command pairs): decoded at 42 clocks per burst period, at 40 (4.8 % fast) and at 46 (9.5 % slow) |
| `nec_rx_decodes_shipped` | the same with the divider of the shipped image, 1,339, at 14,062 clocks per burst period, which is the nominal 562.5 µs at 25 MHz: every command byte is received |
| `nec_rx_no_margin` | **example**: at 39 clocks per burst period, just under the ten execution cycles the program was written for, one frame isn't received correctly; this is why the shipped divider is 1,339 and not 1,406 |
| `ps2_rx_frame`, `ps2_rx_frame_div1` | at dividers 2 and 1 (the shipped image has 1), a PS/2 frame is received as one word with data, odd parity and framing bits in place |
| `jtag_loopback`, `jtag_tdi_bits`, `jtag_tms_bits` | every TDI byte with TMS = 0x0F shifts and loops back correctly; separately every TMS byte with TDI = 0 shifts on the TCK edges. These aren't all TMS/TDI pairs. Divider 2 |
| `jtag_tdi_bits_div1`, `jtag_tms_bits_div1` | the two statements about TDI and TMS on the TCK edges at divider 1, the setting of the shipped image |
| `jtag_loopback_div1_fails` | **example**: at divider 1 the looped back byte 0x01 isn't received |
| `ws2812_waveform_div1`, `ws2812_waveform_div3` | every green byte with red and blue zero gives 7d high then 3d low for a one, 2d high then 8d low for a zero, plus 20 idle clocks. This doesn't establish the full reset/latch interval. At divider 3 the bit rate is 800 kHz at 24 MHz and 833.3 kHz at 25 MHz |
| `ws2812_drives_div1`, `ws2812_drives_div3` | the same waveforms, stated of what the chip drives: the pin's output enable is on in every clock |
| `can_tx_frame` | for every payload byte of a one byte frame with identifier 0x123, CAN_TX is recessive for 16 clocks, then carries the host encoded stuffed frame (SOF, identifier, RTR, IDE, r0, DLC, data, CRC-15, CRC delimiter, ACK slot, ACK delimiter, EOF, intermission) bit for bit at 25 clocks per bit, then stays recessive |
| `can_rx_decodes` | sampling CAN_TX once per bit, a receiver model that destuffs and checks the CRC and the fixed form bits recovers the identifier and the payload |
| `can_ack_seen`, `can_no_ack` | against the node model the ACK slot is sampled dominant and the RX FIFO holds the single word 0; with the bus left recessive it holds 1 |
| `can_codec_ids` | **codec**: encoder and receiver model round trip for every 11-bit identifier with payload 0x55 |
| `crc15_check_vector` | **codec**, **example**: the CRC-15 of the ASCII string "123456789" is 0x059E, the check value of the CRC catalog entry for CRC-15/CAN |
| `swd_write_delivers`, `swd_write_delivers_div1` | a DP address-8 write reaches the target with data bytes `[b, 0xA5, ~b, b]`, passing parity checks, and the RX FIFO holds ACK OK (all 256 values of `b`, dividers 2 and 1). The FIFO is looked at in the model; no named theorem has the host's read of this acknowledge on MISO, though `pins_read` with `pins_swd_write` would give it. `pins_read_swd` is about the read transaction |
| `swd_read_returns`, `swd_read_returns_div1` | a DP address-0 read leaves ACK OK, the target word from the same 256-word family and its parity bit in the RX FIFO |
| `swd_request_fields` | for all 16 combinations of APnDP, RnW and A[3:2], at fixed data, the target decodes a well-formed request, and the RX FIFO holds one word for a write and three for a read |
| `swd_write_wire`, `swd_read_wire`, `swd_write_wire_div1`, `swd_read_wire_div1` | at dividers 2 and 1, for the DP address-8 write and address-0 read, with the 256-word family above, SWDIO before each of 54 SWCLK rising edges matches the specified request, turnaround, ACK, data, parity and idle sequence; not every request/data combination |
| `usb_tx_bus` | for a DATA0 packet with payload `[b, 0x5A]`, started by the host, the transmitter drives J for 20 clocks, then every symbol of the reference encoder's stream (SYNC, PID, payload, CRC16, stuffed and NRZI encoded) for one bit time of 16 clocks, then SE0 for two bit times and J for one, then releases D+. The trace tells driven from released by the output enable of D+ alone; that D- is driven and released with it is in `pins_usb_tx`, on the RTL |
| `usb_loopback` | the same packet through a loopback of D+ and D- into the receiver (Pico-PIO-USB's edge detector and NRZI decoder on machines 1 and 2): the bytes the host collects are the packet's bytes before stuffing, and the interrupt flags show the transmitter's end of packet and the receiver's start and end |
| `usb_rx_nominal`, `usb_rx_fast`, `usb_rx_slow`, `usb_rx_margin_fast`, `usb_rx_margin_slow` | for DATA0 payload `[b, 0x5A]`, the receiver recovers all 256 payloads at each of five discrete sender bit periods: 16, 15.76, 16.24, 15.5 and 16.5 clocks, with fixed launch phase. The endpoints are ±3.125 % in period (+3.23/-3.03 % in frequency), not a proof of a continuous tolerance interval |
| `usb_rx_stuffing` | **example**: a DATA1 packet with payload `FF FF`, five stuffed bits, comes through |
| `crc16_check_vector`, `crc16_residual` | **codec**: the CRC16 of `123456789` is 0xB4C8 (the CRC-16/USB reference vector, one example) and a byte followed by its CRC16 leaves the fixed residual for every byte |
| `crc_unit_crc32`, `crc_unit_crc16_usb`, `crc_unit_crc16_modbus`, `crc_unit_crc5_usb`, `crc_unit_crc15_can`, `crc_unit_crc8_smbus`, `crc_unit_crc7_mmc` | **example**, one vector each: the streaming program fed the string `123456789` leaves the catalog check value of that CRC in the machine's CRC register, for reflected and unreflected CRCs of widths 5 to 32 |
| `crc_unit_matches_usb`, `crc_unit_matches_can` | for every pair of bytes the CRC unit configured as CRC-16/USB gives `crc16`, the host side reference of the USB encoder, and configured as CRC-15/CAN gives `crc15`, the reference of the CAN encoder |
| `i2c_pec_write`, `i2c_pec_read` | the unchanged I2C program with the CRC unit on (`crcIn`, CRC-8) leaves the SMBus PEC of the address and data byte in the CRC register, for writes and for reads |
| `uart_rx_modbus` | the unchanged UART receiver with the CRC unit on (CRC-16/MODBUS, seeded by the host) receives `b` and 0x5A and leaves their Modbus RTU CRC in the register |

`uart_tx_stream` is the one statement about runs of any length and about every divider (`pins_crc_stream`, about the
RTL, is for any length too, at divider 1). It doesn't cover idle gaps between bytes (the machine then stalls at its
`pull` with the line high, and nothing is proved about resuming), FIFO overflow, a host that reacts to the chip, a
divider register of 0, or the receiver. Can a real host meet its premise? Through the SPI port one write takes about 320
clocks, and a frame is `80 d`. So for a sustained stream it can from divider 5 up, and at dividers 1 to 4 only for the
bytes the FIFO buffers.

The I2C theorems feed the controller as fast as its FIFO takes words. That's the worst case for the START, STOP and bus
free times, and faster than anything behind the SPI port. The target model doesn't stretch the clock, and rise times
aren't modeled. The I2C, rate and PEC theorems load the firmware through the same loader as every scenario, including
its initialization PINCTRL (`Firmware.initPins`), which is also what the firmware JSON hands the host driver.

### How the kernel runs the chip

A protocol theorem is a claim about hundreds or thousands of runs of the chip model. `native_decide` would compile the
model and run it, which trusts Lean's compiler and leaves an axiom behind. The kernel can evaluate the same model, but
it unfolds one definition at a time, and one run after the other would take hours. What it does fast is arithmetic on
natural numbers, which it hands to GMP, a C library for large numbers.

`lean/Corollary/Lanes` uses that. A register of `n` runs is one natural number with 64 bits for each run, its lane, and
one addition, shift or mask of such numbers does the operation in every lane.

| module | what it packs |
|---|---|
| `Pack` | words: the bitwise operations, shifts, rotations, reversal, decrement, comparison with 0 |
| `Machine` | one execution cycle of a state machine |
| `Chip` | one clock of the chip, host writes and reads |
| `Env`, `Slave`, `Target` | the environments: stimulus, loopbacks, the I2C target, the SWD target, the CAN node |
| `Thread` | runs. Where data steers a program (`jmp x--`, `jmp pin`, `wait`), the lanes are split by the answer, and joined again when they differ in data only |
| `Check` | a condition on the trace and the final state of every lane |
| `Trace` | conditions on traces: levels, runs of a level, sampling at clock edges |

Every definition there comes with a theorem that says what it is in one lane: the operation of the model on the state of
that run, for every program, configuration and state. `check_sound` puts them together, so one closed statement that the
kernel evaluates (`decide +kernel`) proves a property of every lane. A theorem about every byte is one evaluation with
256 lanes, or several with fewer lanes where one would need too much memory. `crc_unit_matches_usb` runs all 65,536
pairs of bytes in one. The evaluator isn't trusted: a mistake in it would make a proof fail.

### Theorems that aren't protocol runs

* **Relocation** (`lean/Corollary/Proofs/Relocate.lean`, kernel checked, no evaluation). Does a program still do the
  same when it sits further up in the memory? `tick_moved` compares a machine with one whose program, wrap bounds and
  program counter are moved up by `n` words. One execution cycle of the second is that of the first, with the program
  counter moved by `n`, for every configuration, state, pin level and instruction word. Two kinds of instructions are
  excluded: one that loads the program counter from data (`out pc`, `mov pc`), and a `jmp` that arrived through
  `out exec`, `mov exec` or the host. This covers all programs, but only one execution cycle of one machine. It isn't
  lifted to whole chip runs, and that a program counter stays inside its program isn't proved. `usbTx_fixed_origin` and
  `i2c_relocatable` show the two kinds of shipped program. The emitted firmware JSON carries `"relocatable"`, computed
  from the words, and only for `usb_tx` it's false.
* **pioasm agreement** (`lean/Corollary/Proofs/Pioasm.lean`, kernel checked by `decide` and `decide +kernel`). These are
  statements about words, not behavior.
  * `isa`: Corollary's assembler gives each of 1,499 instructions that pioasm 2.3.1 accepts for PIO version 0 the word
    pioasm gives it. The table has every operand value of every instruction at delay and side-set 0 (972), every jump
    condition to every address (256), and `nop` with every delay and side-set value under a mandatory side-set of 0 to 5
    bits and an optional one of 1 to 4 bits (271). So the operands are covered in full, and so is the field for delay
    and side-set, but not every combination of the two.
  * Eleven generated theorems state that the shipped ports (`uart_tx`, `uart_rx`, `spi_cpha0`, `spi_cpha1`, `i2c`,
    `set_scl_sda`, `ws2812`, `usb_tx`, `usb_edge`, `usb_nrzi`, `nec_rx`) assemble to pioasm's words, wrap bounds and
    side-set directive for the upstream source. `ws2812` is compared with the pico-examples source at tag sdk-1.5.1.
    (The current upstream file has other delays.)
  * `shipped_words` states that the emitted firmware carries those words, and `words_of_output` that this holds at every
    divider.
* **Regression examples** (`lean/Corollary/Proofs/Regression.lean`, kernel checked). Five finite examples of RP2040
  behaviors that the model was corrected to follow. Side-set wins over the instruction's own pin write. `mov exec` and
  `out exec` ignore their own delay. Under autopull, where a machine fetches its next word by itself, `pull` is a fence:
  it takes no new word while the OSR, the register whose bits go out, still has data. And automatic FIFO stalls set the
  debug flags. They are about specific states and not quantified over all machine states.
* **Assembler examples** (`lean/Corollary/Proofs/Asm.lean`, kernel checked). Three finite examples of the assembler
  rejecting out of range operands, duplicate or missing labels and fields that overflow the instruction. They aren't a
  proof that every invalid program is rejected. The `*_assembles` theorems state that each shipped program assembles.
* **The decomposition of one clock** (`ChipState.step_eq` in `lean/Corollary/Tick.lean`, kernel checked): for every
  state, pad vector and host operation, `ChipState.step` is the host read, then one step of each machine, then the host
  write, then the synchronizer shift. The one-clock test below uses the middle part as its reference.

### The axiom check

An axiom is a statement that a proof takes for granted. `lean/Corollary/Axioms.lean` checks in every build which ones
ours use. It walks every theorem of every module under `Corollary` (taken from the environment, so a theorem added later
is covered) and computes its axioms as `#print axioms` does. The build fails if

* a theorem depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A `native_decide` leaves an
  axiom of its own for each use, and so does a `bv_decide` that has compiled code check a certificate, so neither
  passes;
* an `axiom` is declared in one of these modules, used or not;
* one of the results listed in the file is missing (the bijection, the layouts, the UART stream theorems and every
  theorem that runs the chip), so a theorem these pages name can't disappear unnoticed;
* a `.lean` file under `lean/Corollary/` isn't imported by `Axioms.lean`, so its theorems wouldn't be walked.

It prints the count. On this tree:

```
axiom check under Corollary: 619 theorems in 77 modules (2821 more generated by Lean) depend on no
axiom other than propext, Classical.choice and Quot.sound.
```

The first number is the theorems whose names stand in the sources. The eleven rows of the pioasm table (`pioasm_ports`)
are among them, because each row begins with the name of its theorem. The others are the fields of structures that are
propositions, what a command generates under names of its own (`ite_proj` and `proj_lemmas` in the RTL proof) and what
Lean makes of definitions. The check walks those too.

Two tests in the file run the check on planted declarations. In the first, an `axiom`, a `native_decide`, theorems that
use them and a missing name all have to be reported. The second has kernel proofs only and has to pass. One limit: Lake
doesn't re-elaborate `Axioms.lean` when a file that nothing imports is added, so a warm local build can miss a new
module. A clean build, as in CI (the runs that GitHub starts on every push), always runs the import check.

The check itself is in `lean/Corollary/Axioms/Check.lean`. `lean/Rtl.lean` and `lean/RtlPins.lean` run it on the RTL
proofs, where it also accepts the axioms that `bv_decide` leaves and counts them: 258, under 681 theorems in 92 modules,
4,299 with the generated ones. It knows such an axiom by its statement, that Lean's checker accepts the certificate of a
SAT solver, not by its name. A test in `Rtl.lean` plants an axiom with such a name and another statement, and a theorem
by `native_decide`, and both have to be reported. The check doesn't run the certificate again, and it can't tell who
declared the axiom: one of exactly that form, written by hand, would be accepted and counted too. So it is told in which
modules such axioms may be, and everywhere only those under `lean/Rtl/` are named. The same axiom in any other module is
an error, and another test plants one. The sources have none written by hand: the only two `axiom` declarations in
`lean/` are the planted ones of the tests. The names of the theorems that a check requires are only names, too. What the
theorem behind a name says is for a reader to look up.

`lean/Wave.lean` and `lean/Pio.lean` run it in the same way. The first prints 361 theorems in 26 modules and 258
certificates, the second 225 theorems in 12 modules and 258. The certificates are those of the RTL proof that these
libraries import. They add none of their own.

## Layer 2: RTL against the model (`src/`, `lean/Rtl/`, `test/`)

The SystemVerilog is a transcription of the Lean semantics: `corollary_sm.sv` follows `SM.tick` case by case with the
same names. That the two agree is checked in two ways, by proof and in simulation.

### By proof (`lean/Rtl/`)

[`docs/RTL_PROOF.md`](RTL_PROOF.md) describes the proof. In short:

* `tools/rtl/regen.sh` has Yosys read `src/*.sv` and writes each module's netlist as Lean definitions, and Z3, a solver
  for logical formulas, compares that text with what Yosys itself writes for such solvers (its SMT export).
* `chip_clock`: if the registers of these netlists hold a state of the model, then after one clock they hold that state
  after `ChipState.step`, for every level of the input pins and every host operation.
* `full_run_reset`: from reset, for every sequence of input pins, every output signal but MISO is the model's in every
  clock, with the operations that the SPI port decodes from those pins.
* `frame_eq` says what the port decodes from a write frame, one register write, and `onPins_run` uses it to turn a
  theorem about the model into one that starts at reset and at the SPI pins. The frame is one waveform of 326 clocks
  (the table in [`docs/RTL_PROOF.md`](RTL_PROOF.md)). The theorems `pins_*` are that for every shipped program, at least
  one each.
* `read_frame` and `read_eq` say the same of a read in the same waveform, for every register but GPIO_IN: MISO shows the
  word that the model returns. `session_run` is for any sequence of such writes and reads, none of them of GPIO_IN (with
  one such read it says nothing about the others either), and the theorems `pins_read_*` are the reads of what the
  receiving programs received.

What isn't covered?

* what the port makes of any other SPI waveform,
* a read of GPIO_IN (and `session_run` says nothing about the other reads of a session that has one),
* the reset pulse,
* the time between two clock edges,
* the netlist after synthesis, which other tools compare with the Verilog ("The netlist of the layout" below).

[`docs/RTL_PROOF.md`](RTL_PROOF.md) lists every limit and what the proof trusts.

### In simulation (`test/`)

The RTL is also checked against the model in lockstep. These runs are samples, but they reach things that the proof
leaves out: other SPI waveforms, reads of GPIO_IN, another tool's reading of the SystemVerilog, and the routed netlist.

* `lake exe corollary emit` runs each scenario of `lean/Corollary/Scenarios/` on the model and writes the scenario (host
  operations with their clocks, environment) and the golden trace (physical outputs every clock, host read results).
* The cocotb harness replays the scenario on the RTL through the real SPI port. Host operations are scheduled so their
  commit lands on the exact clock the model assumed (the offsets are derived from the RTL and checked by
  `test_write_timing`). The environment (stimulus schedule, loopback wiring with optional pull downs, I2C target, CAN
  node, SWD target) is the same state machine implemented separately in Python and Lean. That the two are equal is
  checked on the exercised traces.
* Every clock the harness compares `uio_out`, `uio_oe` and `uo_out[7:1]` with the golden row and checks that the Python
  environment produced the same pad vector as the Lean environment. Host-visible registers are compared when a scenario
  reads them: every host read result is compared with the model's. State that reaches neither a pad nor a read in a
  scenario isn't compared in that scenario.

These runs are cycle-functional: they count clocks, and how long a clock takes plays no role. Every scenario, the port
tests and the I2C driver tests run a 20 ns cocotb clock and the host driver tests a 40 ns one, whatever the protocol.
The comparison is in clocks, and no test depends on the period. In the USB scenario 16 simulated clocks are one bit time
at 24 MHz on silicon and something else in simulated nanoseconds. The gate level run has no cell delays either
(`-gno-specify`). A run of its own has them (`tools/netlist/delays.py`, below). That the logic meets a 40 ns clock comes
from the static timing analysis of the layout ([`docs/RESULTS.md`](RESULTS.md)), and the rates of the protocols follow
from the counted clocks and the frequency of the clock.

Here is what happens in the 32 scenarios. The names are those of the files in `scenarios/`.

| scenario | what happens in it |
|---|---|
| `uart_tx` | UART transmit, four bytes |
| `uart_rx` | UART receive, three bytes and a framing error |
| `uart_duplex` | UART transmit and receive at once, two bytes each way |
| `spi_loopback` | SPI loopback in mode 0, three words |
| `spi_modes` | SPI loopback in modes 1, 3 and 2, one byte each, the machine reconfigured in between |
| `spi_link` | the SPI controller and the SPI target on two machines wired to each other: two transactions, three bytes each way |
| `i2c` | the pico-examples program at divider 2, a write then a read with a repeated START against the model of the target |
| `i2c_fast` | the same with `i2c_fast` on the Pmod pins |
| `i2c_sniff` | `i2c_fast` with the sniffer on a second machine listening to the same pins. The host pops the sniffer's words while the transfer runs |
| `edges_uart` | the edge timer watching the UART transmitter's pin |
| `nec_rx` | the NEC receiver fed two frames |
| `ps2_rx` | PS/2, three frames, one with wrong parity |
| `jtag` | JTAG loopback, two words |
| `ws2812` | WS2812, two color words |
| `can_tx` | CAN: a one byte and a two byte data frame, each acknowledged by the node model, then the ACK words read back |
| `swd` | SWD against the target model: a DP write and a DP read back to back, an AP write whose data words arrive late so the machine stalls with SWCLK low, an AP read, every RX word read back |
| `usb` | USB: transmitter, edge detector and decoder on the three machines, D+ and D- looped back with the bus pulls, a DATA0 and a DATA1 packet. The host collects each packet through SMn_ADDR, an executed `push` and the RX FIFO, then re-arms the receiver |
| `crc` | CRC-32 and CRC-15/CAN on two machines at once over the check string, then CRC-16/USB and CRC-7/MMC, the registers read back |
| `host_regs` | a register walk: FIFO overflow and underflow flags, debug clears, interrupt force and clear, host executed instructions, GPIO reads, the CRC registers clocked by host executed shifts, restart and program counter writes on a running machine |
| `slot3` | every register of the fourth configuration slot, which has no machine: read, written and read again |
| `regression_full_tx_push_pop` | the host pushes into a full TX FIFO in the clock in which the machine pops it |
| `regression_status_autopull` | a `mov` reads STATUS in the clock of an autopull |
| `regression_alias_imem` | a write to 0x60, an address that isn't mapped, mustn't reach the program memory |
| `regression_gpio_output_read` | reading back a GPIO that is output only, with output and input inversion |
| `regression_exec_delay` | `mov exec` and `out exec` with a delay of their own, which has no effect |
| `regression_sideset_fifo_flags` | side-set against the instruction's own pin write, `pull` under autopull, and the debug flags of automatic stalls |
| six random ones, seeds 1 to 6 | they fill the program memory with mostly runnable but arbitrary instructions and configure every machine arbitrarily, CRC feeds and polynomials included. Then they poke the chip with random pushes, executes, pops, interrupt forces, CRC register accesses and pin stimulus |

Together they compare 642,943 clocks. That is finite coverage, not an exhaustive check of every combination of
instruction, configuration and host operation.

Three further checks run without committed traces.

* **More random scenarios.** `lake exe corollary fuzz <seed0> <count> <dir>` writes wide random scenarios and their
  golden traces to a directory, and `COROLLARY_SCENARIOS=<dir> make` in `test/` replays that directory. Each has 131
  host operations on every writable register, most of them placed on a clock where the addressed machine executes, with
  pin groups on all 20 pins and dividers up to 600. Seeds 1 to 320 pass on the RTL (14,351,820 compared clocks, 41,920
  host operations). CI runs 24 new seeds per run.

  Seeds 1 to 40 also passed on a routed netlist (1,784,601 clocks). It's from a local layout run in November of the RTL
  in `src/`, before the project's new name and the new constant in the ID register. The two RTL changes that were tried
  in the round of fixes that month aren't in it ([`docs/ISSUES.md`](ISSUES.md), FB1).
* **One clock at a time.** `lake exe corollary tick <seed> <count> <file>` draws a random machine state, configuration,
  instruction, FIFO contents, pin and interrupt values and at most one host operation. It writes what the model's clock
  function gives for it (`Tick.clock`, the body of `ChipState.step` for one machine, `ChipState.step_eq`). `test/tick`
  loads each state into `corollary_sm`, clocks once and compares every register and output: 189 bits before the edge and
  601 after it, per vector. 2,000,000 vectors agree (seeds 1001 to 1008, 250,000 each), and CI runs 100,000 new ones per
  run. This covers `corollary_sm` and its FIFOs. The register file, the machine chain, the pin view and the SPI port are
  covered by scenarios only.
* **Coverage.** `test/coverage` runs the scenarios and the I2C driver tests on a Verilator model of `src/` and reports
  statement, branch, condition term and toggle coverage. The table is below.

These are samples, not proofs: they say nothing about states and schedules that weren't drawn.

Coverage says how much of the source was in use during the tests: which statements ran, which way each branch went, and
which bits changed at least once. For `src/` (Verilator 5.036, counts above zero, "line" is Verilator's statement
points):

The committed scenarios, the port tests and the I2C driver tests (39 tests):

| source | line | branch | condition terms | toggle |
|---|---|---|---|---|
| `corollary_fifo.sv` | 6/6 | 8/8 | 13/13 | 208/208 (100 %) |
| `corollary_host_spi.sv` | 3/3 | 22/22 | 16/16 | 160/160 (100 %) |
| `corollary_sm.sv`, any instance | 77/77 | 53/54 | 56/58 | 1508/1792 (84.2 %) |
| `corollary_sm.sv`, machine 0, 1, 2 alone | 71, 71, 70 of 77 | 46, 50, 45 of 54 | 54, 51, 50 of 58 | 82.9, 76.5, 78.9 % |
| `tt_um_robertboy18_corollary.sv` | 34/34 | 22/22 | 85/90 | 1282/1776 (72.2 %) |
| all of `src/` | 120/120 (100 %) | 105/106 (99.1 %) | 170/177 (96.0 %) | 3158/3936 (80.2 %) |

With the wide random seeds 1 to 40 added:

| source | line | branch | condition terms | toggle |
|---|---|---|---|---|
| `corollary_fifo.sv` | 6/6 | 8/8 | 13/13 | 208/208 (100 %) |
| `corollary_host_spi.sv` | 3/3 | 22/22 | 16/16 | 160/160 (100 %) |
| `corollary_sm.sv`, any instance | 77/77 | 54/54 | 58/58 | 1776/1792 (99.1 %) |
| `corollary_sm.sv`, machine 0, 1, 2 alone | 77, 77, 77 of 77 | 53, 54, 54 of 54 | 58, 58, 58 of 58 | 96.4, 97.8, 98.5 % |
| `tt_um_robertboy18_corollary.sv` | 34/34 | 22/22 | 85/90 | 1573/1776 (88.6 %) |
| all of `src/` | 120/120 (100 %) | 106/106 (100 %) | 172/177 (97.2 %) | 3717/3936 (94.4 %) |

What the committed tests alone leave uncovered:

* `corollary_sm.sv`, one branch and two condition terms. A blocking `push` on a full RX FIFO (stall, RXSTALL set) is
  never taken, and FDEBUG never clears TXSTALL or RXSTALL. The wide seeds cover all three.
* `tt_um_robertboy18_corollary.sv`, five condition terms: the read of a configuration register of the fourth slot, which
  has no machine and returns the reset constants. These figures were measured before scenario `slot3` (which addresses
  every register of that slot) was added, and on an RTL version with named reset constants that was then reverted. The
  figures of today's tree are below this list. A scratch scenario generated from the model, which reads every register
  of the slot, writes each and reads them again, agrees with the RTL (23,540 clocks, 24 reads), but it isn't part of the
  committed suite ([`docs/ISSUES.md`](ISSUES.md), R19).
* Toggle, without the wide seeds: no pin group base at 16 or above, no `out` count of 16 or more, no side-set wider than
  3 bits, no divider of 1,024 or more, and `pins_out[14..19]` never high. With them, two kinds of bits remain. Some
  can't toggle: pins 20 to 31, which don't exist, the signals and status fields of the fourth slot, constant bits, and
  bits the RTL doesn't store. The others are a few high divider bits of machines 1 and 2.

Measured again on 2026-12-26, on the sources as they are and with `slot3` among the scenarios (40 tests):

| source | line | branch | condition terms | toggle |
|---|---|---|---|---|
| `corollary_fifo.sv` | 6/6 | 8/8 | 13/13 | 208/208 (100 %) |
| `corollary_host_spi.sv` | 3/3 | 20/20 | 16/16 | 160/160 (100 %) |
| `corollary_sm.sv`, any instance | 77/77 | 53/54 | 56/58 | 1508/1792 (84.2 %) |
| `corollary_sm.sv`, machine 0, 1, 2 alone | 71, 71, 70 of 77 | 46, 50, 46 of 54 | 54, 51, 50 of 58 | 82.9, 76.5, 78.9 % |
| `tt_um_robertboy18_corollary.sv` | 34/34 | 22/22 | 82/83 | 1293/1894 (68.3 %) |
| all of `src/` | 120/120 (100 %) | 103/104 (99.0 %) | 167/170 (98.2 %) | 3169/4054 (78.2 %) |

With the wide random seeds 1 to 40 added:

| source | line | branch | condition terms | toggle |
|---|---|---|---|---|
| `corollary_fifo.sv` | 6/6 | 8/8 | 13/13 | 208/208 (100 %) |
| `corollary_host_spi.sv` | 3/3 | 20/20 | 16/16 | 160/160 (100 %) |
| `corollary_sm.sv`, any instance | 77/77 | 54/54 | 58/58 | 1776/1792 (99.1 %) |
| `corollary_sm.sv`, machine 0, 1, 2 alone | 77, 77, 77 of 77 | 53, 54, 54 of 54 | 58, 58, 58 of 58 | 96.4, 97.8, 98.5 % |
| `tt_um_robertboy18_corollary.sv` | 34/34 | 22/22 | 82/83 | 1583/1894 (83.6 %) |
| all of `src/` | 120/120 (100 %) | 104/104 (100 %) | 169/170 (99.4 %) | 3727/4054 (91.9 %) |

Without the wide seeds, the open branch and two of the three open terms are those of the first point above. The third is
a write into the configuration of the fourth slot, which can't happen: `a_sm_built` is false for that slot. The shares
of toggled bits are smaller than in the first two tables because there are 118 more bits to count, the configuration
registers of the fourth slot. They keep their reset values, and synthesis removes them ([`docs/ISSUES.md`](ISSUES.md),
M16).

Would these runs notice a bug? We put twelve bugs, one at a time, into copies of `src/corollary_sm.sv`
(`test/tick/mutants.sh` lists the edits, and three of them are bugs the October review found) and ran them again.
Numbers are failing tests, or mismatching vectors in the last column. "-" means not rerun because fewer seeds already
found it.

| seeded bug | committed scenarios | 8 wide seeds | 40 wide seeds | 20,000 one-clock vectors |
|---|---|---|---|---|
| host push on a full TX FIFO in the clock of a pop (October) | 1 | 0 | 0 | 143 |
| `mov status` before the autopull of the same clock (October) | 1 | 0 | 0 | 2 |
| `mov status` before the host pop of the same clock | 0 | 0 | 0 | 4 |
| an instruction handing over to `exec` keeps its delay (October) | 3 | 2 | - | 122 |
| a machine push doesn't see the host pop of the same clock | 0 | 3 | - | 31 |
| relative interrupt numbers ignore the machine index | 4 | 5 | - | 467 |
| a stalled one bit `in` clocks the CRC | 0 | 0 | 2 | 6 |
| `jmp pin` reads the pins rotated by the input base | 6 | 4 | - | 82 |
| a debug flag set in the clock of its clear survives | 0 | 0 | 0 | 16 |
| non-blocking `pull` on an empty FIFO loads zero | 1 | 0 | 4 | 32 |
| wrap lands one instruction past the target | 23 | 4 | - | 197 |
| `wait` doesn't apply its side-set | 2 | 5 | - | 909 |
| detected | 8 of 12 | 6 of 12 | 8 of 12 | 12 of 12 |

The committed scenarios miss four, all interactions inside one clock. The wide seeds add two of them, and the one-clock
test finds all twelve. The scenario columns were measured with the 27 scenarios and three driver tests that existed
before the four new scenarios of November. The one-clock column was measured again after the last change of that month,
with the same counts.

Twelve bugs are a small sample, and we chose them. So `tools/netlist/faults.py` draws 5,110 faults at random and plants
them in the circuit that Yosys makes of `src/`, one at a time. A fault is an output of a gate that is stuck or inverted,
another gate, an input from another net, or a register with another reset value or another next value. 4,744 of them
change a reset value, or a next value or an output in some state, and the other 366 change nothing.

| check | faults that it finds | with the rows above |
|---|---|---|
| the 32 scenarios: 23 outputs in each clock, and MISO where the host reads | 2,964 | 62.48 % |
| the reset values of the registers, one by one | 87 more | 64.3 % |
| one clock from each of 100,000 random states: the next values of all registers and the pins | 1,665 more | 99.4 % |
| the comparison of the two circuits for all states, for the 394 faults that are left | the last 28 | 100 % |

So the scenarios alone would have missed 38 % of the faults that change something. 87 of these are changed reset values,
and nothing has to run to see them. One clock from random states finds nearly all the others, and for what is left
there is the comparison for all states. That was done for 394 faults. For 366 of these circuits ABC showed that they are
the same as the one without a fault, and for each of the other 28 the SAT solver in Yosys found a state in which they
differ. No fault was left open. Such a comparison can't miss a fault that changes a next value or an output in some
state. That is the reason for the proof in `lean/Rtl` and for the comparison of the netlist.

One caveat: the random states and the comparison don't ask whether the chip can get into a state, and it can't get into
all of them. So some of these faults may never show in a run from reset.
[`tools/netlist/README.md`](../tools/netlist/README.md) has the table for each source file, and
`tools/netlist/faults.tsv` every fault with the line it sits on.

The harness itself is checked too. It rejects overlapping, unordered or incomplete SPI transactions, missing golden
reads, truncated row sets, duplicate stimulus times and ambiguous loopback destinations. The other tests:

* **26 offline unit tests** (`test/test_unit.py`) cover those checks and the host driver: initialization, pin
  retargeting and the pin role checks, inversion composition, relocation and the fixed origin of `usb_tx`, configuration
  restoration, readback, bounded polling and the cost of a transaction in port operations. They also compare the USB
  encoders with published CRC values and hand checked packets.
* **31 more** (`test/test_pio2corollary.py`) cover the `.pio` converter. They check that the Lean tables of the pioasm
  comparison are the ones generated from the stored pioasm output, and that the stored sources are the upstream files.
* **Four port tests** exercise the SPI port outside the scenarios: the ID read, the clock in which a write becomes
  visible, reads and writes at an odd SCK period of 13 clocks and at a long asymmetric one, and a transaction of 104
  clocks, whose extra edges should be ignored. The RTL fails the last one: its counter wraps after 64 clocks and the
  port takes the next 40 for a second command. So the test is marked as an expected failure
  ([`docs/ISSUES.md`](ISSUES.md), R1).
* **Four cocotb tests of the driver** (`test/test_driver.py`) run its loader and its I2C transfer helper on the RTL,
  through an SPI adapter that replaces the board SDK's bit-banging: I2C reads and writes of 0, 1, 4, 5 and 16 bytes,
  `i2c_fast` on the Pmod pins, a retargeted transfer, and address and data NAKs followed by recovery and another
  transfer.
* **Five more** (`host/test_host_rtl.py`) run the driver as shipped: its bit-banged transaction moves the SPI pins of
  the RTL through a board object, with four clocks per port write. They cover register access, program readback
  (`verify`, with a changed word and a changed register found and named), the three scripts in `examples/` unchanged,
  and how much the UART receiver holds while the host doesn't read.
* **`host/smoke.py`** runs the driver and the examples under the MicroPython Unix port against a register-level stand-in
  for the board and the chip. That checks the language subset, not the chip.

None of this is a test on a physical board.

One comparison isn't with the model. `tools/pio_random/` lists 1,500 PIO files drawn at random from GitHub, with 1,480
distinct programs. `tools/pio2corollary.py` accepts 1,415 of them with their instruction words unchanged, 89 with a note
on something that the chip doesn't have: 8 ask for joined FIFOs, a directive that is dropped, and 81 have a GPIO from 20
to 31 in the configuration of the conversion. An RP2040 PIO emulator written by someone else can judge 688 of the 1,415,
and they run on the RTL next to that emulator, with the same words and the same input levels. Seven output pins, the
registers X, Y, ISR and OSR and the level of the RX FIFO are equal in each of 960 clocks, for 674 programs with the
emulator as published and for all 688 with two errors in it corrected. An output pin moves in 302 of them, and 268
receive words. Autopull and autopush are off, the pin setup is generic, and the other 727 programs were converted but
not run. [`tools/pio_random/README.md`](../tools/pio_random/README.md) has the details.

### Drawings and PIO programs in general (`lean/Wave/`, `lean/Pio/`)

[`docs/DRAWINGS.md`](DRAWINGS.md) explains the drawings, and this is the reference for the theorems with all their
premises. If you only want to know what they are good for, the list in the summary above is enough.

* `Drawing.on_pins`: a drawing, a program and a list of words for the TX FIFO, as functions of the payload. From reset
  the host loads the program, sends the words and switches the machine on. If `Drawing.check` evaluates to true, the
  output pins of the netlists show the drawing in every clock, and at its end the RX FIFOs hold the words that the
  drawing says. This holds for every payload, all lengths of the breaks and every stimulus on the input pins that is
  high until the machine is on and then fits the drawing. `Drawing.exists_input` gives such a stimulus.
* `Drawing.frames_on_pins`: if `Drawing.again` evaluates to true as well, the drawing repeats, as `Drawing.Repeats`
  says. `Drawing.again` can only succeed for a program that takes one word for a frame at a `pull` that changes no pin,
  without autopull, and with no other machine on. What happens:
  * From reset the host loads the program and switches the machine on. Then it writes words, reads the RX FIFO or other
    registers and rests, in any order and any number of times. (It reads neither GPIO_IN nor the RX FIFO of another
    machine.)
  * Each word gives the drawing, with its breaks at their shortest, from the clock on in which the machine, back at its
    `pull`, looks for a word and finds it.
  * The machine is back there `T` clocks after a frame has begun, which can be before the drawing is over. If a word is
    there already, the next frame begins then. Up to that clock, and in it, the frame is as drawn in every column. In a
    column in which every output is at rest (at its constant level of the first column, or open) it is as drawn until
    the first edge of the next frame.
  * All of this is about the clocks up to the end of the session, and the last frame may have had only `T` of its clocks
    by then.
  * So a host that waits for the end of the drawing gets the whole drawing. A quicker one can cut off its end, but only
    if the frame is long. Two words over SPI are at least 326 clocks apart (`arrivals_apart`). The frames that they
    start are at most `div - 1` clocks closer than that, because the machine looks for a word every `div` clocks
    (`frameAt_apart`).
  * In all clocks that aren't among the first `T` of a frame the output pins are at the levels of the first column. What
    the host sees on MISO in its reads of the RX FIFO, with what is left in there, are the words of the frames in order.

  The premises:
  * each word is the one that the drawing has for some payload, and none is in the TX FIFO when the machine is switched
    on;
  * the flags TXOVER, RXUNDER and RXSTALL of the machine are clear at the end;
  * the session lasts until the machine is back at its `pull` after the last frame;
  * all input pins are high until the machine is on, and they fit the drawing in the first `T` clocks of every frame.
    Between the frames they may do anything.

  `Wave.TwoBytes.two_bytes` is a session that meets all of them: "H" as drawn until the start bit of "i" begins, which
  are 526 of the 561 clocks of the drawing, and "i" in all 561.
* `Drawing.fed_on_pins`: `Drawing.again` once more, for a host that keeps up (`KeepsUp`).
  * The host may queue up to four words before it switches the machine on. Then it writes the others, rests, and reads
    any register but GPIO_IN and the RX FIFOs.
  * The program is back at its `pull` after `T` clocks, a multiple of the clock divider. Frame `i` begins `T * i` clocks
    after the first one, for any number of words, if word `i` is on time (`OnTime`). On time means that it is there by
    then, and that it wasn't written before frame `i - 4` had begun, when the TX FIFO gets room for it.
  * A frame is as drawn for `T` clocks and for as many more as the `pull` of the next frame takes with its delay,
    because until then no pin moves (`Waits.hold`). A drawing of this length is there in full, and the next one follows
    without a gap.
  * The program may not put anything into the RX FIFO, which is checked for its 32 words. Then no word is lost. That is
    proved here (`Runs.unlost`, `Waits.unlost`), while the theorems above have it as a premise.
  * The other premises are as before: all input pins are high until the machine is on, and they fit the drawing in the
    first `T` clocks of every frame.
  * `filled_keepsUp` is the usual host of this kind: it fills the FIFO, switches the machine on, and sends a word every
    `T` clocks. `Drawing.gapless_on_pins` is about the one that queues nothing and sends a word every `T` clocks
    (`feed`).
* `Player.plays`: this for a drawing that is nothing but letters, `n` steps of `w` bits, and the pins then have the bits
  of all words in order.
  * `Player.every_waveform` and `Player.every_waveform_eight` are the two instances. They have no premise: for every
    function from steps to levels and every number of words there are words for which the pins have these levels, if the
    host sends a word every 352 clocks. With one pin, at divider 1, step `s` begins `337 + 11 * s` clocks after the
    switch on and lasts 11 clocks. With GPIO 0 to 7, at divider 8, it begins after `409 + 88 * s` clocks and lasts 88.
  * `Player.every_waveform_fed` and `every_waveform_eight_fed` are the same for every host that keeps up, and they name
    the words (`wordsOf`): the levels in order, the first one in bit 0.
  * The kernel evaluates one frame of each program. Neither program is among the shipped images or in a scenario, but
    `tools/draw/replay/replay.py check` plays random words with both on the RTL, once from a host that sends one every
    352 clocks and once from one that queues some and then has a random rhythm. It's 1,000 words each time, and the pins
    are as in the theorem in every one of 352,000 clocks.
* `Says`: the form of the theorems in the files that `draw` writes. The Lean file includes the picture file of the user
  as a string (`include_str`), `Wave.read` parses it, and the theorem is about the drawings that come out:
  `Piece.OnPins` for one drawing from reset, `Piece.Repeats` or `Hears` for many, and `Piece.Arrives` for two chips.
  * What the file leaves open is in the statement as a `Choice`: the extra clocks of the first cell and the words of the
    host. `Page.allows` says which choices the file allows. A `lead`, `send` or `get` line is binding. Without `send`
    the host sends no payload bit that the chip doesn't show, and without `get` every payload bit that comes in is in a
    word for the host.
  * `Piece.Repeats` also says that in every session the next frame cuts off nothing but clocks at rest, and none of the
    first `n` clocks. The number `n` in the theorem is a lower bound and need not be the best one.
  * `tools/draw/judge.py` states the theorems once more in a second file, with the picture file that it was given
    itself, and Lean has to accept the first file as their proof. There the theorem about many frames also says how many
    clocks the drawing has.
* `hears_on_pins`: a list of drawings, each with the words that the program takes for it and the words that it brings
  in. If `hears` evaluates to true, which is one evaluation for each drawing, then the program hears them, as `Hears`
  says.
  * From reset the host loads the program, puts up to four words into the TX FIFO and switches the machine on. Then it
    writes words, reads the RX FIFO or other registers and rests, in any order and any number of times. (Again it reads
    neither GPIO_IN nor the RX FIFO of another machine.)
  * From the switch to the end of the session the input pins show drawings of the list, in any order, one right after
    the other, each with any payload and with breaks of any length.
  * Then the output pins are as drawn in each of them. What the host sees on MISO in its reads of the RX FIFO, with what
    is left in there, are the words of these drawings in order.
  * The premises: all input pins are high until the machine is on, what the host writes are the words that the drawings
    take, each is there when its drawing begins, and the three flags are clear at the end.
  * `hears` is given the states in which the program may stand between two drawings, and it checks each drawing from all
    of them. They are the places (instruction, clock phase and synchronizer), the register bits that may have changed
    and the pins that may have any level. It can only succeed without autopull, with no other machine on, and if the
    program hasn't asked for its next word when a drawing is over.
* `uart_rx_stream`: this for the shipped UART receiver at divider 1, with two drawings, the line at rest for one clock
  or longer and one byte with the levels of `uart_rx_drawn`. So it gets any number of bytes right, at the full rate or
  with pauses. `Wave.TwoBytes.two_bytes_heard` is a session that meets every premise.
* `Wave.Address.only_when_called`: this for a device of 14 instructions on a serial line, 8 clocks per bit, with ten
  drawings. One is the line at rest and one its address `0x48` with the answer after it. The other eight are for the
  other bytes, one for each bit in which they can differ from the address first. `every_byte` says that each of the 256
  bytes is in one of them. So for every sequence of bytes, each call takes the next word of the host and its low byte
  goes out, and after every other byte TX stays high. `answers` is a session that meets every premise, with a word from
  the host. The program is written by hand and isn't one of the shipped images.
* `Drawing.arrives`: two copies of the netlists, their pins joined by the wires of one drawing. The payload that the one
  host sends is in the RX FIFO of the other chip at the end, however much later the sender starts, with each bit where
  the word of the receiver has it. Both chips run on one clock. `Drawing.arrives_apart` is for two clocks that drift
  apart (`Drift`), by as much as the listener can stand. There the listener is switched on at least `k` of its clocks
  before the sender (`k` is 1 in all of these files), and then the sender hasn't come to the first edge of the drawing
  yet. `tools/draw/links.tsv` has what came out for 22 drawings, 15 of them with a theorem, and for each of these
  `tools/draw/judge.py --link` has stated the theorem once more about the picture file it was given.
* `uart_tx_drawn`, `uart_rx_drawn` and `uart_rx_tolerates`: the shipped UART as a drawing, and what bit times its
  receiver takes at divider 1. If the start bit begins at a clock, it's more than 68/9 and up to 76/9 clocks. Wherever
  it begins, it's 69/9 to 76/9 clocks.
* `Pio.every_on_pins`: a program that uses neither autopush nor autopull nor data as an instruction does on the netlists
  what the RP2040's datasheet says, if two more things hold. Either only one machine is on, or no program waits for an
  IRQ flag or clears one. And whenever an instruction looks at a pin in the run, the RP2040 and the chip see the same
  level there, although it takes another number of clocks on its way in. At the start there are at most four words in
  each TX FIFO. From then on the host writes to the TX FIFOs, reads the RX FIFOs and sets and clears IRQ flags, in any
  order, and it forces no instruction. What it gets when it reads an empty RX FIFO is left open, as in the datasheet.
  * A program that looks at no pin doesn't need this last condition (`Pio.blind_on_pins`).
  * One that looks only at inputs does what an RP2040 does whose inputs change one clock earlier, if the synchronizers
    of these pins are on there and not bypassed (`Pio.inputs_on_pins`).
  * `Pio.readback_on_pins` is a program that reads its own output and gives the host another word than the datasheet
    says.

  [`docs/ISA.md`](ISA.md) has the conditions in full and what happens outside of them.

The check of a drawing is one evaluation in Lean's kernel, `decide +kernel`, in as many lanes as there are open bits,
plus one. Why is that enough for all their combinations? That is `tick_mix` in `lean/Wave/Mix.lean`. Take an odd number
of runs that follow the same path: in one clock, for every program, configuration and state, their XOR is the run for
the XOR of their data. An evaluation in which the path depends on an open bit fails, so nothing has to be remembered
about the program. A comparison is no such case if one bit settles it in every run: that bit is then the same for every
payload (`mix_nonzero`).

What is run and not proved: `tools/draw/simulate.py` plays the programs of drawings on `src/` in Icarus Verilog, with
random payloads and inputs, and compares the pins with the drawing. `tools/pio_spec/` compares `lean/Pio/Spec.lean` with
an RP2040 emulator on 688 programs from GitHub. `tools/draw/decode/` asks sigrok's decoders what they see in a drawing:
for 41 of the 44 drawings of sigrok's list that have a theorem they say what the letters mean, for each of 100 random
values. A theorem says that the pins carry the drawing. This is a check that a decoder finds in the drawing what we have
written down for it, and not a comparison with the standard ([`tools/draw/SIGROK.md`](../tools/draw/SIGROK.md)).

## Layer 3: synthesis and layout

The Tiny Tapeout flow for the IHP SG13CMOS5L PDK (LibreLane, OpenROAD, Yosys, Magic, KLayout) turns the Verilog into a
layout. (A PDK, process design kit, is what the factory gives out about its process: the cells, their timing, the rules
for the geometry.) What comes out of it, the routed netlist of gates, runs the same cocotb suite.
[`docs/RESULTS.md`](RESULTS.md) has the counts of each build. It also explains the wire capacitances the flow is given
so that the layout has no slew, capacitance or fanout violations.

The gate level run of the first netlist failed every scenario with X, the simulator's sign for an unknown value, on one
bit. The FSTAT and FLEVEL reads showed machine 1's RX FIFO count stuck at X from reset onwards, and a scan of all
107,000 nets after reset found exactly that flip-flop and what it drives. Its D input was X while reset was held. Why?
ABC had restructured the synchronous reset into the counter's logic so that, with the flip-flop's own output unknown, no
gate saw a controlling value. With real levels, 0 or 1, the function is always zero under reset, so silicon would reset
correctly. The failure comes from the simulator, which carries an X further than it has to (four-state pessimism).

The fix was to use the asynchronous reset pin that the flip-flop cells already have. Every register is now reset by
`rst_n` directly, the reset muxing disappears from the logic, and the gate level suite matches the RTL. The memories
(program words, FIFO storage, configuration slots) are one register per word, written in generate loops, since Yosys
doesn't accept asynchronously reset writes to arrays. A first version as flat vectors with indexed part selects
synthesized to shifters and cost timing (below).

### The netlist of the layout (`tools/netlist/`)

The proof in `lean/Rtl` is about the Verilog, and the layout is made from a netlist. Two checks close that gap for the
netlist that GitHub's runner built from today's `src/` (run 52039677341 of the `gds` workflow, SHA-256 `84b7b21b...` in
[`tools/netlist/README.md`](../tools/netlist/README.md), and the flow on our own machine gives the same file).

* **It is the same circuit.** `equal.py` has Yosys read the Verilog, and the netlist with each cell replaced by its
  function in the PDK's library. It cuts both at their registers and compares the next value, the reset and the clock of
  each of the 2,584 registers and the 24 output pins. The other 118 registers of the Verilog, the configuration of the
  fourth slot, have to keep their reset value. ABC shows all 7,894 comparisons equal, for all values of the registers
  and the inputs at once and whatever the bits are that the Verilog leaves open. The reset values are equal too, so from
  reset on the two do the same in every clock. With one gate or one connection of the netlist changed it says so in 39
  of 40 cases, and the change in the other one makes no difference (`tools/netlist/equal.txt`). This trusts Yosys, ABC
  and the functions in the library, and it isn't a theorem in Lean.
* **It does the right thing with its delays.** `delays.py` puts the delays that the layout flow has extracted, 77,819
  from an input to an output of a cell and 80,448 of wires, into the PDK's models of the cells. Then it plays all 32
  scenarios in Icarus Verilog with a clock of 40 ns: 642,943 clocks. 23 of the 24 outputs are compared with the model in
  each clock, and MISO at each rising edge of SCK in a read. It doesn't get that far if the file has no number for one
  of these paths through a cell, for one of its cases where the delay depends on the other inputs, or for a wire to a
  cell or an output pin. (`test_delays.py` takes such numbers away to see it stop.)

| corner | clocks | outputs that differ from the model | bits read on MISO | wrong | the latest change of an output after a clock edge |
|---|---|---|---|---|---|
| slow: 1.08 V, 125 °C | 642,943 | 0 | 6,976 | 0 | 4.6 ns |
| fast: 1.32 V, -40 °C | 642,943 | 0 | 6,976 | 0 | 2.0 ns |

  Icarus takes one delay for each pair of an input and an output of a cell, so these are the largest of its cases at the
  slow corner and the smallest at the fast one. It checks no setup and hold times. For those there is the timing
  analysis of the layout.

The `gds` workflow repeats both for each layout that it builds, the first one with four changed netlists instead of 40.
Some of the other checks are smaller on GitHub than in this file, too. `test` plants 511 random faults and not 5,110,
other ones on each run, and `lean` simulates five of the eleven pairs of chips with two clocks, those from Jane Street's
pictures, with a quarter of the rounds. The theorems about the 1,396 programs from GitHub are in none of the workflows.
They come from one run, and `tools/pio_random/theorems.tsv` is its record. `lean` runs the same script on 1,500 made-up
files, to see that it fails if a file, an assembler refusal, a theorem or a line of that table gets lost.

## What the checks caught

Each of these was found by a check or a review, not by a failure in use. [`docs/ISSUES.md`](ISSUES.md) has the full
ledger.

* **A false theorem.** The SPI loopback at divider 1 doesn't hold: the two-stage input synchronizer makes `in pins`
  sample the previous bit. It is kept as `spi_loopback_div1_fails` and the limit is in the register documentation.
* **A harness timing bug.** The first lockstep runs disagreed by one clock because the harness sampled registered
  outputs at the rising edge, before nonblocking assignments settled. All sampling and driving moved to the falling
  edge. The RTL was right.
* **An unknown value at gate level**, the stuck FIFO counter described above, which led to the asynchronous reset.
* **A slow corner miss.** Writing the memories as flat vectors with indexed part selects made synthesis build shifters,
  and the program memory read path missed the 40 ns clock by 60 ps at the slow corner. One register per word, read
  through multiplexers, fixed it ([`docs/RESULTS.md`](RESULTS.md)).
* **A merge that lost code.** Merging two branches that each added an environment class to `test/test.py`, git kept one
  copy of their identical tails and truncated the CAN node class. The CAN scenario failed, and the class was restored.
* **A rate that isn't what it seems.** The I2C theorems state the shortest SCL low and high phases, which showed that
  divider 2 (390.6 kHz) leaves SCL low for 1.2 µs, under fast mode's 1.3 µs. `i2c_fast` is the program written for that
  rate.
* **A second one.** Then we measured every bus time, not only SCL low and high. At 97.7 kHz the START and STOP sequences
  of the pico-examples driver are 3.2 µs where standard mode asks for 4.0 and 4.7 µs, when the FIFO is filled ahead of
  the program (`i2c_timing_div8_short`). Two table entries per level meet it (`i2c_timing_div8`). Through the SPI port
  the host can't be that fast: with the unchanged driver and the port at its fastest, START hold and STOP setup measured
  976 clocks on the RTL, 39 µs at 25 MHz.
* **A program with no margin.** The pico-examples NEC receiver at exactly ten execution cycles per burst period loses a
  frame from a sender that is slightly fast (`nec_rx_no_margin`), so `nec_rx` ships with a divider 5 % lower.
* **An overstated trust claim.** These pages said the bijection was kernel checked because `bv_decide` produces a
  certificate. `#print axioms` showed the certificates were checked by compiled code (`bv_decide`'s native axioms), the
  same trust base as `native_decide`. The two theorems were reproved with the kernel's own evaluator. The axiom check
  now keeps such claims true by failing the build.
* **Dead logic that cost routing.** The pin registers kept bits that no output or read can observe. Now they store only
  the observable ones. That took the layout with three machines from 1,987 overflowing global routing cells to none, in
  the same run that added the CRC unit ([`docs/DESIGN.md`](DESIGN.md)).
* **Four places where the RTL differed from the model and the suite didn't reach.** A host write to a full TX FIFO in
  the clock the machine pops it was dropped. `mov status` read the TX level from before the autopull refill. Writes to
  0x60..0x7F landed in program memory. And GPIO_IN read zero for the output only pins. All four are fixed in the RTL,
  and each is now a scenario.
* **A counter that wrapped, outside the model.** The SPI port's 6-bit counter kept counting past 40, so a transaction of
  more than 64 clocks was decoded as a second command. A reviewer found it by reading, and
  `test_spi_overlong_transaction` shows it. A saturating counter fixes it in the RTL, but the layouts with it missed the
  limits for slew or hold, so the tapeout RTL keeps the wrapping counter and the test is marked as an expected failure
  ([`docs/ISSUES.md`](ISSUES.md) R1).
* **Driver failures outside model proofs.** The exported I2C image lacked the initialization PINCTRL used by the proof
  harness, long transfers could block on full FIFOs, retargeting missed absolute waits and inversion masks, and restore
  lost explicit configuration. Image metadata, transfer scheduling, validation and regression tests now cover these
  cases.
* **A driver that drove the chip's inputs.** On the demo board the SDK makes every `ui_in` a microcontroller output, so
  the driver's port writes drove GPIO 15..19 against the peripherals that PS/2, USB receive, JTAG TDO and CAN RX read.
  Both reviewers found it by reading the SDK source. The constructor now turns those pins back into inputs, and port
  writes keep their level.
* **A harness false pass.** A trace could end with an SPI transaction unfinished. Validation now requires every full
  transaction and its read comparison to finish.
* **A CI false pass.** The test workflow ran `! grep failure results.xml`, which succeeds when the file is missing. It
  now runs `cocotb_tools.check_results`.
* **A blind spot in a new test.** The first generator of one-clock vectors didn't find one of the seeded bugs in 20,000
  vectors. Now the generator puts thresholds next to the values they are compared with. The seeded bugs are kept as a
  script, so that the test's sensitivity can be measured again.
* **A stand-in that agreed with a wrong assumption.** An example script pushed 32-bit words into `crc_stream`, whose
  pull threshold is 8. The register-level stand-in board accepted it, and the run on the RTL didn't. Both were fixed,
  and it's why the examples also run on the RTL.
* **Electrical limits the layout broke.** The static timing reports of the first layout with three machines listed 339
  slew, 42 capacitance and 246 fanout violations that the documentation had understated. The flow's wire load estimates
  were half the extracted load. With capacitances fitted to the extraction and a few more repair settings the layout has
  none ([`docs/RESULTS.md`](RESULTS.md)).

## Trust list

Every result above rests on something that isn't proved. Here is each such thing, with the reason why we trust it and
what limits the damage if we're wrong.

* **Lean's kernel and the axioms `propext`, `Classical.choice`, `Quot.sound`.** They are the base of every Lean proof,
  and the axiom check fails the build on any other axiom, except for those of `bv_decide` in the RTL proofs. The kernel
  does arithmetic on natural numbers with GMP, and the evaluations of the protocol runs lean on that heavily. No theorem
  about the model trusts Lean's compiler. The ones about the RTL do, for the certificates of `bv_decide` (next item).
  The files that `corollary emit` writes do too: the firmware words and golden traces come from the compiled model.
* **The step from the SystemVerilog to Lean.** The proof about the RTL is about the netlists that Yosys makes of its
  modules, so it trusts Yosys's reading of the SystemVerilog. It also trusts Z3, which compares the Lean text with
  Yosys's own SMT export, and compiled code, which checked the 258 certificates of `bv_decide`.
* **What the RTL proof doesn't reach** ([`docs/RTL_PROOF.md`](RTL_PROOF.md) has the list), above all what the SPI port
  makes of any waveform but the one of the theorems. There agreement rests on simulation: the lockstep scenarios, the
  random scenarios, the one-clock test of `corollary_sm`, with the coverage and seeded bug figures above as the measure
  of how much they reach. A divergence there, outside what was run, wouldn't be caught.
* **Narrower pin registers in the RTL.** The model's pin value and direction registers are 32-bit words. The RTL stores
  only the bits an output or a host read can observe (values of GPIO 0..19, directions of GPIO 0..7). The pads are
  proved to be the model's, and so is what a host reads in a session without a read of GPIO_IN. The pads are also
  compared on every clock, and GPIO reads when a scenario makes them. So the proof and the lockstep check cover this
  between them, but it is a place where the RTL isn't a literal transcription.
* **The SPI port isn't in the Lean model.** The model takes a host operation as a register read or write on a given
  clock, and the port that produces it exists only in the RTL. It is checked by the four port tests and by every host
  operation of every scenario reaching the register file on the intended clock, at one SCK period except in
  `test_spi_slow_odd_periods`. That a write frame is one register write, and a read frame one register read, is also
  proved for one waveform of 326 clocks, about the port's netlist (`frame_eq`, `read_frame`). Other waveforms rest on
  the tests.
* **Two copies of each environment.** The stimulus, loopback, I2C target, CAN node and SWD target models exist in Lean
  and in Python, because the proofs need them in Lean and cocotb in Python. The harness compares their pad vectors in
  every clock of a run. Differences outside those traces can remain undetected.
* **Peer models and expected waveforms are our reading of the specifications.** The I2C target, the CAN node, the SWD
  target, the NEC frame and the frame shapes the theorems compare against are written from the protocol documents, not
  taken from a vendor model. The limits beside the measured times (I2C minimums, USB tolerance) are quoted, not
  formalized.
* **What a drawing means, and what an RP2040 does.** A theorem about a drawing is only as good as the drawing. It's also
  only as good as `Drawing.Shows` and `Drawing.Fits` in `lean/Wave/Drawing.lean`, which say what its characters stand
  for, and the parser in `lean/Wave/Page.lean`, which takes the text file apart. It is about the program in the Lean
  file. That the JSON file for the driver has the same program rests on the tool that writes both, and on the runs of
  these files in `tools/draw/simulate.py`. `lean/Pio/Spec.lean` is our transcription of the RP2040 datasheet. The
  emulator it is compared with is somebody else's reading of the same pages, and no RP2040 was measured. The way of a
  level from the pad to a machine is only in our transcription (`Pio.Inlet`): in the comparison with the emulator both
  get the levels at their machines.
* **Shared reference functions.** USB and CAN transmit theorems compare against the encoder that also supplies the
  transmitter's host data. They establish that the chip sends what the encoder says, not that the encoder follows every
  rule of the standard. The catalog check vectors, the receiver models and the published packets in `test/test_unit.py`
  are finite checks of the encoders.
* **pioasm's output as recorded.** The pioasm comparison is against the JSON that pioasm 2.3.1 printed, stored in
  `tools/pio/pioasm/`. pioasm is a C++ program and isn't modeled. `test/test_pio2corollary.py` checks that the Lean
  tables are generated from those files, that the sources are the upstream blobs and, with pioasm installed, that pioasm
  still prints the same. That the table has every operand value pioasm accepts rests on reading its grammar.
* **The one-clock bench.** `test/tick/tick_tb.v` loads registers by hierarchical assignment and carries a copy of the
  top level's address decode for the host strobes, about 12 lines. The seeded bugs are the evidence that the bench
  detects differences.
* **The comparison of the netlist.** That the netlist of the layout is the circuit of the Verilog is what ABC says about
  two circuits that Yosys has read, one of them with the functions of the cells in the PDK's library. A mistake of these
  tools, or a cell that doesn't do what the library says, wouldn't be caught there. The gate level runs use the PDK's
  Verilog models of the cells, which are other files than that library.
* **Simulation without timing.** All simulations but those of `tools/netlist/delays.py` are cycle-functional. Timing is
  trusted to OpenSTA on the extracted layout with the PDK's libraries.
* **The demo board.** The driver's use of the Tiny Tapeout SDK follows a reading of the SDK source and a stand-in board.
  Pin modes, port behavior and access time on the real board are unmeasured.
* **Tools.** Yosys, ABC, OpenROAD, Magic, KLayout, Icarus Verilog, Verilator, cocotb, the PDK and the Lean toolchain are
  trusted.

## Reproducing

```
cd lean && lake build            # proofs, axiom check and executable
lake build KernelProofs          # uart_tx_frame_div1 and _div3 restated, seconds
lake build Rtl RtlPins           # the RTL does what the model does, every program from its pins
lake build Wave Pio draw         # drawings, PIO programs in general, and the tool for drawings
lake exe corollary emit ..       # firmware/, scenarios/ (golden traces); git status stays clean
cd ../test
python -m unittest -v test_unit test_pio2corollary  # 26 and 31 offline tests
make                             # 45 cocotb tests
python -m cocotb_tools.check_results results.xml
```

How long does that take? The three Lean builds from clean, as one build with seven files at a time on a server, took 196
minutes of processor time and 38 minutes of wall time, with 6.2 GB for the largest process. The RTL proof and its
protocols take 44 of the 196 minutes together. These are the long files of the model, all in `lean/Corollary/Proofs/`:

| what it proves | file | minutes of processor time |
|---|---|---|
| I2C timing | `I2cTiming.lean`, `I2cFast.lean` | 18 and 17 |
| the NEC receiver in real time | `NecShipped.lean` | 32 |
| the NEC receiver at three sender speeds | `NecNominal.lean`, `NecFast.lean`, `NecSlow.lean` | 12, 17 and 13 |
| USB | `Usb.lean` | 16 |
| the I2C rates | `I2cRates.lean` | 4 |
| the bijection of the instruction set | `Isa.lean` | 6 |

`lake build` works on as many files at once as there are cores, or `LEAN_NUM_THREADS` if that is set. 22 of the files
need more than 3 GB each, so set it to 1 on a machine with 8 GB, as the `lean` workflow does. GitHub's runner for
private repositories (2 cores, 8 GB) took 81 minutes for that workflow, one file at a time: 62 for the model, 17 for the
RTL and its protocols and 1.5 for the netlists. `Wave`, `Pio` and `draw` came after that. They are 14 minutes of
processor time on the server, with 4.6 GB for the largest process. The cocotb suite takes 4.5 minutes.
[`docs/RTL_PROOF.md`](RTL_PROOF.md) has the commands that make the netlists of `lean/Rtl` again from `src/` and compare
them with Yosys's own export.

Random scenarios, the one-clock test with its seeded bugs, and coverage:

```
cd lean && lake exe corollary fuzz 1 8 /tmp/wide
cd ../test && COROLLARY_SCENARIOS=/tmp/wide make COCOTB_TEST_MODULES=test FST=-none
cd tick && make N=100000 SEED=1
make N=20000 SEED=2 && ./mutants.sh vectors-2-20000.txt
cd ../coverage && make && make report
```

The coverage run needs Verilator 5.036 or newer on `PATH`. (`--no-timing` is for the one delay in `test/tb.v`.) A
failing wide scenario is named `test_scenario_wide<seed>` and `lake exe corollary fuzz <seed> 1 <dir>` writes it again.

The gate level run uses the routed netlist from the Tiny Tapeout flow as `test/gate_level_netlist.v`, `PDK_ROOT`
pointing at the IHP PDK, and Icarus Verilog 13 (version 12 leaves the standard cells' delayed timing check nets
undriven, so every flip-flop reads X):

```
cd test && make GATES=yes
```

The comparison of that netlist with the Verilog, the scenarios with its delays and the planted faults
([`tools/netlist/README.md`](../tools/netlist/README.md) says where the files come from):

```
tools/netlist/pdk.sh /tmp/pdk
python3 tools/netlist/equal.py <netlist.v> /tmp/pdk/sg13cmos5l_stdcell_typ_1p20V_25C.lib
python3 tools/netlist/delays.py <netlist.v> /tmp/pdk <delays.sdf> slow
python3 tools/netlist/faults.py --jobs 4 --out faults.tsv
```
