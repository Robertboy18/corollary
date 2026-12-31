import Corollary.Programs.Emitted
import Rtl.ChipH
import Rtl.PinsCan
import Rtl.PinsCrc
import Rtl.PinsEdges
import Rtl.PinsI2c
import Rtl.PinsI2cFast
import Rtl.PinsI2cRestart
import Rtl.PinsI2cSniff
import Rtl.PinsJtag
import Rtl.PinsNec
import Rtl.PinsPs2
import Rtl.PinsRead
import Rtl.PinsSpi
import Rtl.PinsSpiTarget
import Rtl.PinsSwd
import Rtl.PinsUart
import Rtl.PinsUsb
import Rtl.PinsWs2812
import Corollary.Axioms.Check

/-!
# Checking shipped programs from the SPI pins

The protocol theorems in `Rtl/Pins*.lean`, which are the ones named `pins_*` in the list at the end
of this file, start at reset and give the chip nothing but levels on SCK, MOSI, CS_n and the pads.
The other theorems in those files are steps towards them. Some are about a chip that is already
loaded, and some take the run of the model as a hypothesis, which the protocol theorems then prove.

`emitted` says which images the protocol theorems load, and `emitted_names` that these are all the
images that `corollary emit` writes. `session_run` and `pins_read` say what the host reads back on
MISO, the first one for a whole session in which no read is of GPIO_IN. The last two commands fail
the build if a module under `Rtl/` isn't imported here, or if one of their theorems rests on an
axiom other than the three of Lean's logic and those that `bv_decide` adds (see `Rtl.lean`).
-/

namespace Rtl.Chip

open Corollary Corollary.Programs Corollary.Proofs

/-- **The images of the pin theorems are the shipped ones.** `corollary emit` writes
`firmware/<name>.json` from the entry `name` of `allFirmware`.

Not shipped are the images of the theorems with a divider in their name, and the two controllers
that make the traffic for the I2C sniffer (`i2cFast 2`) and for the SPI target
(`spiLinkController 4`). SPI modes 2 and 3 are the images of modes 0 and 1 with SCK inverted at the
pad. The three USB programs are placed one above the other, as the host driver does it, and so is
the I2C sniffer above the controller that it listens to. `set_scl_sda` is a table and not a program.
Its words are the ones that the sessions of the I2C controllers send for START, repeated START and
STOP (`i2cTbl`). -/
theorem emitted :
    allFirmware.lookup "uart_tx" = some (uartTx 1) ∧ allFirmware.lookup "uart_rx" = some (uartRx 1) ∧
    (∀ cpol cpha, (allFirmware.lookup (if cpha then "spi_cpha1" else "spi_cpha0")).map
      (fun fw => { fw with outInv := if cpol then 1 <<< spiSck else 0 }) = some (spiMode cpol cpha 1 8)) ∧
    allFirmware.lookup "spi_target" = some (spiTarget 1) ∧ allFirmware.lookup "i2c" = some (i2c 1) ∧
    allFirmware.lookup "i2c_fast" = some (i2cFast 1) ∧ (allFirmware.lookup "set_scl_sda").map Firmware.words = some i2cTableWords ∧
    (allFirmware.lookup "i2c_sniff").map (·.at i2cFastProgram.lines.length) = some i2cSniffAt ∧
    allFirmware.lookup "jtag" = some (jtag 1) ∧ allFirmware.lookup "ps2_rx" = some (ps2Rx 1) ∧
    allFirmware.lookup "ws2812" = some (ws2812 1) ∧ allFirmware.lookup "can_tx" = some (canTx canDiv) ∧
    allFirmware.lookup "nec_rx" = some (necRx necDiv) ∧ allFirmware.lookup "swd" = some (swd 1) ∧
    (allFirmware.lookup "usb_tx").map (·.at usbTxOrigin) = some usbTxAt ∧
    (allFirmware.lookup "usb_edge").map (·.at usbEdgeOrigin) = some usbEdgeAt ∧
    (allFirmware.lookup "usb_nrzi").map (·.at usbDecOrigin) = some usbDecAt ∧
    allFirmware.lookup "edges" = some (edges 1) ∧ allFirmware.lookup "crc_stream" = some (crcStream crc32) := by
  refine ⟨rfl, rfl, fun cpol cpha => ?_, rfl, rfl, rfl, by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases cpol <;> cases cpha <;> rfl

/-- These are all the images that `corollary emit` writes. -/
theorem emitted_names : allFirmware.map (·.1) = ["uart_tx", "uart_rx", "spi_cpha0", "spi_cpha1", "spi_target", "i2c", "i2c_fast",
    "set_scl_sda", "ps2_rx", "jtag", "ws2812", "can_tx", "swd", "usb_tx", "usb_edge", "usb_nrzi", "crc_stream", "edges", "i2c_sniff",
    "nec_rx"] := rfl

end Rtl.Chip

open Corollary.Axioms

run_cmd checkImports `Rtl

run_cmd check `Rtl [
    ``Rtl.Chip.onPins_eq, ``Rtl.Chip.onPins_run, ``Rtl.Chip.emitted, ``Rtl.Chip.emitted_names, ``Rtl.Chip.pins_uart_tx,
    ``Rtl.Chip.pins_uart_tx_div3, ``Rtl.Chip.pins_uart_rx, ``Rtl.Chip.pins_uart_rx_div3, ``Rtl.Chip.pins_spi, ``Rtl.Chip.pins_spi_cs,
    ``Rtl.Chip.pins_spi_loopback_div2, ``Rtl.Chip.pins_i2c_write, ``Rtl.Chip.pins_i2c_read, ``Rtl.Chip.pins_jtag_tdi,
    ``Rtl.Chip.pins_jtag_tms, ``Rtl.Chip.pins_jtag_loopback_div2, ``Rtl.Chip.pins_ps2, ``Rtl.Chip.pins_ps2_div2, ``Rtl.Chip.pins_ws2812,
    ``Rtl.Chip.pins_ws2812_div3, ``Rtl.Chip.pins_usb_tx, ``Rtl.Chip.pins_usb_loopback, ``Rtl.Chip.pins_can_tx, ``Rtl.Chip.pins_can_ack,
    ``Rtl.Chip.pins_nec, ``Rtl.Chip.pins_nec_div4, ``Rtl.Chip.pins_swd_write, ``Rtl.Chip.pins_swd_read, ``Rtl.Chip.pins_swd_write_div2,
    ``Rtl.Chip.read_frame, ``Rtl.Chip.read_eq, ``Rtl.Chip.read_sees, ``Rtl.Chip.session_run, ``Rtl.Chip.pins_read,
    ``Rtl.Chip.pins_read_uart, ``Rtl.Chip.pins_read_spi_loopback_div2, ``Rtl.Chip.pins_read_jtag_loopback_div2,
    ``Rtl.Chip.pins_read_i2c, ``Rtl.Chip.pins_read_ps2, ``Rtl.Chip.pins_read_nec, ``Rtl.Chip.pins_read_swd,
    ``Rtl.Chip.pins_read_usb, ``Rtl.Chip.pins_read_can, ``Rtl.Chip.pins_edges, ``Rtl.Chip.pins_i2c_fast_write,
    ``Rtl.Chip.pins_i2c_fast_read, ``Rtl.Chip.pins_i2c_sniff_write, ``Rtl.Chip.pins_i2c_sniff_read, ``Rtl.Chip.pins_i2c_sniff_restart,
    ``Rtl.Chip.pins_spi_target, ``Rtl.Chip.pins_crc_stream, ``Rtl.Chip.pins_crc_check, ``Rtl.Chip.pins_read_i2c_fast,
    ``Rtl.Chip.pins_read_spi_target, ``Rtl.Chip.pins_read_i2c_sniff, ``Rtl.Chip.pins_read_edges] [`Rtl]
