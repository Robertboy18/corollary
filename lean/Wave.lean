import Wave.Mix
import Wave.Run
import Wave.Drawing
import Wave.Check
import Wave.Sound
import Wave.Text
import Wave.Synth
import Wave.Pins
import Wave.Again
import Wave.Follow
import Wave.Home
import Wave.Frames
import Wave.Stream
import Wave.Listen
import Wave.Link
import Wave.Page
import Wave.Meets
import Wave.Uart
import Wave.TwoBytes
import Wave.Address
import Wave.Tolerance
import Wave.Gapless
import Wave.Player
import Wave.Drift
import Wave.Clocks
import Corollary.Axioms.Check

/-!
# Using timing diagrams as specs

Draw one line per pin and leave the data bits open. Lean checks whether a program matches that
picture for every payload and compatible input. See `docs/DRAWINGS.md` for examples and
`lean/Draw.lean` for the command line tool.

* `Wave.Mix`: if the data don't decide what a machine does next, its runs can be added modulo 2
  (`tick_mix`).
* `Wave.Run`: so one packed run stands for all payloads (`runRows_sound`), and a row may last any
  number of clocks longer (`runMarked_stretch`).
* `Wave.Drawing`, `Wave.Text`: drawings, what they mean, and their text form.
* `Wave.Check`, `Wave.Sound`: `Drawing.check`, and what it proves about the model of the chip
  (`Drawing.sound`).
* `Wave.Pins`: the same at the RTL pins, from reset (`Drawing.on_pins`).
* `Wave.Again`: the check of one more frame, from every state in which the last one can leave the
  program (`Drawing.again`), and the same for a list of drawings that may come in any order
  (`hears`).
* `Wave.Follow`, `Wave.Home`, `Wave.Frames`: words that wait in the FIFOs change nothing, and a
  program at its `pull` stays as it is. So any number of frames follow from that check
  (`Drawing.Again.stream`).
* `Wave.Stream`: the same at the RTL pins, for every host session of writes, reads and
  rests (`Drawing.frames_on_pins`). As long as the session lasts, each frame is as drawn, with its
  breaks at their shortest, until the next one begins, and where all outputs are at rest until the
  first edge of the next one.
* `Wave.Gapless`: frame after frame without a gap, at the pins. One theorem is for a host none of
  whose words is late and none comes before the FIFO has room for it (`Drawing.fed_on_pins`), the
  other one for a host that sends them exactly at the pace of the frames
  (`Drawing.gapless_on_pins`).
* `Wave.Player`: so there are words with which a program of six instructions plays any waveform, of
  any length (`Player.every_waveform`), from every host that keeps up (`Player.every_waveform_fed`).
* `Wave.Listen`: the world outside decides which drawing comes next, and when. This is about every
  sequence of them, at the pins (`hears_on_pins`).
* `Wave.Link`: two copies of the Verilog, joined by the wires of one drawing (`Drawing.arrives`).
* `Wave.Drift`: two clocks that drift apart, and what a listener still knows about the wires then
  (`Drawing.heardApart`).
* `Wave.Clocks`: two copies of the Verilog with a clock of their own, on the wires of one drawing
  (`Drawing.arrives_apart`).
* `Wave.Page`: the parser for the files in which people draw (`read`), and the form of a theorem
  about such a file (`Says`).
* `Wave.Meets`: what the files that `draw` writes prove about a file with a picture.
* `Wave.Uart`: the shipped UART against its drawings, and its receiver with any number of bytes.
* `Wave.TwoBytes`: an example of each of the two theorems about many frames, with every premise met.
* `Wave.Address`: a device that answers when it's called by its address and is silent otherwise, as
  a list of ten drawings.
* `Wave.Tolerance`: from the drawing of the receiver to the bit rates that it accepts.
* `Wave.Synth`: a planner that proposes programs for a drawing, for the tool `draw`. Nothing depends
  on it being right.

The commands below fail the build if a module under `Wave/` isn't imported here, or if a theorem
rests on an axiom other than the three of Lean's logic and those that `bv_decide` adds (see
`Rtl.lean`).
-/

run_cmd Corollary.Axioms.checkImports `Wave

run_cmd Corollary.Axioms.check `Wave [``Wave.tick_mix, ``Wave.runRows_sound, ``Wave.runMarked_stretch, ``Wave.Drawing.sound, ``Wave.Drawing.on_pins,
  ``Wave.Drawing.frames_on_pins, ``Wave.hears_on_pins, ``Wave.Drawing.arrives, ``Wave.Reads.says, ``Wave.Piece.on_pins, ``Wave.Piece.repeats, ``Wave.Piece.arrives,
  ``Wave.Drift.steady, ``Wave.Drawing.arrives_apart, ``Wave.Piece.arrives_apart,
  ``Wave.Uart.uart_tx_drawn, ``Wave.Uart.uart_rx_drawn, ``Wave.Uart.uart_rx_stream,
  ``Wave.Uart.uart_rx_tolerates, ``Wave.TwoBytes.two_bytes, ``Wave.TwoBytes.two_bytes_heard,
  ``Wave.Address.only_when_called, ``Wave.Address.every_byte, ``Wave.Address.answers,
  ``Wave.Drawing.fed_on_pins, ``Wave.Drawing.gapless_on_pins, ``Wave.filled_keepsUp, ``Wave.Player.plays_fed, ``Wave.Player.plays,
  ``Wave.Player.every_waveform_fed, ``Wave.Player.every_waveform_eight_fed, ``Wave.Player.every_waveform, ``Wave.Player.every_waveform_eight] [`Rtl]
