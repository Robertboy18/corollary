"""Scan the I2C bus from the Tiny Tapeout demo board.

Copy to the board:
    host/corollary_host.py         ->  /corollary_host.py
    firmware/i2c.json, set_scl_sda.json  ->  /firmware/
    examples/i2c_scan.py           ->  /i2c_scan.py
then, at the REPL:  import i2c_scan; i2c_scan.main()

Wire SDA and SCL (the uio pins printed below) to the bus, with pull-up resistors to 3.3 V;
most I2C Pmods carry them. Each address gets a START, the address byte and a STOP; a target
that acknowledges is reported.
"""

from ttboard.demoboard import DemoBoard
from corollary_host import Corollary

FIRMWARE = "firmware"       # directory of the firmware JSON files on the board
CLOCK_HZ = 25_000_000
SCL_HZ = 100_000            # standard mode


def main(addresses=range(0x08, 0x78), sm=0):
    tt = DemoBoard.get()
    tt.shuttle.tt_um_robertboy18_corollary.enable()
    tt.clock_project_PWM(CLOCK_HZ)
    tt.reset_project(True)
    tt.reset_project(False)

    corollary = Corollary(tt)
    if not corollary.alive():
        raise OSError("no answer from Corollary: is the design selected and clocked?")

    i2c = Corollary.firmware(FIRMWARE + "/i2c.json")
    # START and STOP are four instructions the host hands to the program as data.
    table = Corollary.firmware(FIRMWARE + "/set_scl_sda.json")["words"]
    corollary.load(sm, i2c)
    # 32 execution cycles per SCL period; round the divider up to stay at or under SCL_HZ.
    divider = -(-CLOCK_HZ // (32 * SCL_HZ))
    corollary.set_clkdiv(sm, divider)
    corollary.enable(1 << sm)
    print("SDA on uio[%d], SCL on uio[%d], %d Hz"
          % (i2c["pins"]["sda"], i2c["pins"]["scl"], CLOCK_HZ // (32 * divider)))

    found = []
    for address in addresses:
        try:
            corollary.i2c_write(sm, table, address, [])
            found.append(address)
        except OSError as error:
            if "NAK" not in str(error):
                raise                               # a timeout: the bus is stuck
            corollary.i2c_recover(sm)               # nobody there: free the bus, reload
    print("found", [hex(a) for a in found])
    return found


if __name__ == "__main__":
    main()
