import Rtl.ChipP
import Rtl.PinsUart
import Rtl.PinsSpi
import Rtl.PinsJtag
import Rtl.PinsI2c
import Rtl.PinsPs2
import Rtl.PinsNec
import Rtl.PinsSwd
import Rtl.PinsUsb
import Rtl.PinsCan
import Rtl.PinsEdges
import Rtl.PinsI2cFast
import Rtl.PinsI2cSniff
import Rtl.PinsSpiTarget
set_option linter.all false

/-!
# What the host reads back

The other files of this folder say which words a receiving program leaves in the RX FIFO. Here the
host reads them out, through `pins_read`. In each theorem it loads the program and starts it, rests
until the word is in the FIFO and for any number `m` of clocks longer, and then reads the FIFO, one
frame for each word. The right side is what MISO shows at the rising edges of SCK in these frames.

The program that receives is the image that `corollary emit` writes, except in the two theorems
whose names end in a divider. The controllers that the SPI target and the I2C sniffer listen to run
at dividers of their own, 4 and 2. A read of another register than the FIFO is `pins_crc_stream` in
`Rtl/PinsCrc.lean`.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

/-- UART: whatever byte `b` comes in on the RX line, the host reads the word with it. -/
theorem pins_read_uart (b : BitVec 8) (m : Nat) :
    seesF (readBack (uartRxW 1) (1 + 12 * 8 + m) (Reg.rxf uartRxSm) 1) 0 resetF
      (.stimulus (uartFrame (onClock (loadW uartRxSm (uartRx 1)) 0 + 4) 8 b)) = [onMiso (rxWord b)] :=
  pins_read _ _ _ uartRxSm (by decide) [rxWord b] (by rw [pins_uart_rx b]; exact List.prefix_rfl) m

/-- The SPI controller at divider 2 in all four modes, with MISO wired to MOSI: the host reads the
byte `b` that it sent. -/
theorem pins_read_spi_loopback_div2 (cpol cpha : Bool) (b : BitVec 8) (m : Nat) :
    seesF (readBack (bootW spiSm (spiMode cpol cpha 2 8) [b.setWidth 32 <<< 24]) (97 + m) (Reg.rxf spiSm) 1) 0 resetF spiEnv =
      [onMiso (b.setWidth 32)] :=
  pins_read _ _ _ spiSm (by decide) [b.setWidth 32] (by rw [(pins_spi_loopback_div2 cpol cpha b).2]; exact List.prefix_rfl) m

/-- JTAG at divider 2, with TDO wired to TDI: the host reads the byte `tdi` that it sent. -/
theorem pins_read_jtag_loopback_div2 (tdi : BitVec 8) (m : Nat) :
    seesF (readBack (jtagW 2 0x0F tdi) (97 + m) (Reg.rxf jtagSm) 1) 0 resetF (.loopback [(jtagTdi, jtagTdo)]) =
      [onMiso (tdi.setWidth 32)] :=
  pins_read _ _ _ jtagSm (by decide) [tdi.setWidth 32] (by rw [(pins_jtag_loopback_div2 tdi).2]; exact List.prefix_rfl) m

/-- I2C: for every byte `b` that the target holds, the host reads the address byte as it was on the
bus, and then `b`. -/
theorem pins_read_i2c (b : BitVec 8) (m : Nat) :
    seesF (readBack (i2cW (i2cReadWords picoI2c)) (700 + m) (Reg.rxf i2cSm) 2) 0 resetF (picoI2c.env [b]) =
      [onMiso 0x85, onMiso (b.setWidth 32)] :=
  pins_read _ _ _ i2cSm (by decide) [0x85, b.setWidth 32] (by rw [(pins_i2c_read b).2.1]; exact List.prefix_rfl) m

/-- PS/2: whatever byte `b` the device sends, the host reads the word with it, its parity bit and
its stop bit. -/
theorem pins_read_ps2 (b : BitVec 8) (m : Nat) :
    seesF (readBack (ps2W 1) (961 + m) (Reg.rxf ps2Sm) 1) 0 resetF
      (.stimulus (ps2Frame (onClock (loadW ps2Sm (ps2Rx 1)) 0 + 4) ps2Half b)) = [onMiso (ps2Expected b)] :=
  pins_read _ _ _ ps2Sm (by decide) [ps2Expected b] (by rw [pins_ps2 b]; exact List.prefix_rfl) m

/-- NEC infrared at its real speed: for every command byte `c`, the host reads the four bytes of the
frame. -/
theorem pins_read_nec (c : BitVec 8) (m : Nat) :
    seesF (readBack (necW necDiv) (4 + (necFrameLen (necTestWord c) + 4) * 14062 + m) (Reg.rxf necSm) 1) 0 resetF (necEnv necDiv 14062 c) =
      [onMiso (necTestWord c)] :=
  pins_read _ _ _ necSm (by decide) [necTestWord c] (by rw [pins_nec c]; exact List.prefix_rfl) m

/-- SWD: for every byte `b` in the word of the target, the host reads the acknowledge, the word and
its parity. -/
theorem pins_read_swd (b : BitVec 8) (m : Nat) :
    seesF (readBack (swdW 1 (swdRead false 0)) (253 + m) (Reg.rxf swdSm) 3) 0 resetF (swdEnv [swdDataOf b]) =
      [onMiso swdAckOk, onMiso (swdDataOf b), onMiso (swdParityWord (swdDataOf b))] :=
  pins_read _ _ _ swdSm (by decide) [swdAckOk, swdDataOf b, swdParityWord (swdDataOf b)] (by rw [(pins_swd_read b).2]; exact List.prefix_rfl) m

/-- USB: for every data byte `b` of the packet, the host reads the word that the decoder has
received. -/
theorem pins_read_usb (b : BitVec 8) (m : Nat) :
    seesF (readBack (usbW b) (1200 + m) (Reg.rxf usbDecSm) 1) 0 resetF usbBus = [onMiso (usbWord b)] :=
  pins_read _ _ _ usbDecSm (by decide) [usbWord b] (by rw [(pins_usb_loopback b).1]; exact List.prefix_rfl) m

/-- CAN: for every data byte `b`, the host reads the acknowledge slot as the transmitter sampled it.
It is 0, the dominant level, so the node has acknowledged the frame. -/
theorem pins_read_can (b : BitVec 8) (m : Nat) :
    seesF (readBack (canW b) (canCycles + m) (Reg.rxf canTxSm) 1) 0 resetF canNodeEnv = [onMiso 0] :=
  pins_read _ _ _ canTxSm (by decide) [0] (by rw [(pins_can_ack b).2.1]; exact List.prefix_rfl) m

/-- The I2C controller for fast mode: for every byte `b` that the target holds, the host reads the
address byte as it was on the bus, and then `b`. -/
theorem pins_read_i2c_fast (b : BitVec 8) (m : Nat) :
    seesF (readBack (i2cFastW (i2cReadWords fastI2c)) (400 + m) (Reg.rxf i2cSm) 2) 0 resetF (fastI2c.env [b]) =
      [onMiso 0x85, onMiso (b.setWidth 32)] :=
  pins_read _ _ _ i2cSm (by decide) [0x85, b.setWidth 32] (by rw [(pins_i2c_fast_read b).2.1]; exact List.prefix_rfl) m

/-- SPI: whatever byte `a` the controller sends, the host reads it from the FIFO of the target. -/
theorem pins_read_spi_target (a : BitVec 8) (m : Nat) :
    seesF (readBack (spiTargetW a (a.rotateLeft 1)) (40 + m) (Reg.rxf spiTargetSm) 1) 0 resetF (.loopback spiLinkWires) =
      [onMiso (a.setWidth 32)] :=
  pins_read _ _ _ spiTargetSm (by decide) [a.setWidth 32] (by rw [(pins_spi_target a).1]; exact List.prefix_rfl) m

/-- The I2C sniffer: if it overhears a write of the byte `b` on the bus, the host reads the words of
its report. -/
theorem pins_read_i2c_sniff (b : BitVec 8) (m : Nat) :
    ∃ words : List Word,
      seesF (readBack (i2cSniffW (i2cWriteWords fastI2c b)) (300 + m) (Reg.rxf i2cSniffSm) words.length) 0 resetF (fastI2c.env []) =
        words.map onMiso ∧
      words.map i2cSniffEvent = [.byte 0x84 false, .byte b false, .stop] :=
  ⟨_, pins_read _ _ _ i2cSniffSm (by decide) _ List.prefix_rfl m, (pins_i2c_sniff_write b).2.1⟩

/-- The edge timer: for the waveforms of `pins_edges`, the host reads the words of its report. -/
theorem pins_read_edges (a b : BitVec 6) (m : Nat) :
    ∃ words : List Word, seesF (readBack edgesW (47 + a.toNat + b.toNat + m) (Reg.rxf edgesSm) words.length) 0 resetF
        (.stimulus (edgesPads (4 + a.toNat) (4 + b.toNat))) = words.map onMiso ∧
      (edgesViewOf (4 + a.toNat) (4 + b.toNat) words).1 = [true, false, true, false] ∧
      ∀ lag ∈ (edgesViewOf (4 + a.toNat) (4 + b.toNat) words).2, lag = 5 ∨ lag = 6 :=
  ⟨_, pins_read _ _ _ edgesSm (by decide) _ List.prefix_rfl m, pins_edges a b⟩

end Rtl.Chip
