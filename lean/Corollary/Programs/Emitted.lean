import Corollary.Programs.Can
import Corollary.Programs.Crc
import Corollary.Programs.Edges
import Corollary.Programs.I2c
import Corollary.Programs.I2cSniff
import Corollary.Programs.Jtag
import Corollary.Programs.Nec
import Corollary.Programs.Ps2
import Corollary.Programs.Spi
import Corollary.Programs.Swd
import Corollary.Programs.Uart
import Corollary.Programs.Usb
import Corollary.Programs.Ws2812

/-!
# Files written by `corollary emit`

Lean generates `firmware/` from this list. We commit the files so you can use them without
installing Lean. CI regenerates them and checks for differences.
-/

namespace Corollary.Programs

/-- Every shipped firmware with the name of its files: `corollary emit` writes
`firmware/<name>.json`, `.lst` and `.hex` for each. -/
def allFirmware : List (String × Firmware) :=
  uartAll ++ spiAll ++ i2cAll ++ ps2All ++ jtagAll ++ ws2812All ++ canAll ++ swdAll ++ usbAll ++ crcAll ++ edgesAll ++ i2cSniffAll ++ necAll

end Corollary.Programs
