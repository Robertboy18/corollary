"""Load firmware JSON from the board, check readback and run it.

Copy to the board:
    host/corollary_host.py         ->  /corollary_host.py
    firmware/*.json                ->  /firmware/
    examples/load_firmware.py      ->  /load_firmware.py
then, at the REPL:  import load_firmware; load_firmware.main()

The default image, crc_stream, needs no pins: one instruction that feeds each byte the host
pushes, bit by bit, to the machine's CRC unit. The script streams a message through it and
compares the register with a CRC-32 computed here (0xcbf43926 for b"123456789").
"""

import os

from ttboard.demoboard import DemoBoard
from corollary_host import Corollary

FIRMWARE = "firmware"       # directory of the firmware JSON files on the board
CLOCK_HZ = 25_000_000


def crc32(data):
    crc = 0xFFFFFFFF
    for byte in data:
        for i in range(8):
            crc = (crc >> 1) ^ 0xEDB88320 if (crc ^ (byte >> i)) & 1 else crc >> 1
    return crc ^ 0xFFFFFFFF


def main(name="crc_stream", message=b"123456789"):
    tt = DemoBoard.get()
    tt.shuttle.tt_um_robertboy18_corollary.enable()
    tt.clock_project_PWM(CLOCK_HZ)
    tt.reset_project(True)
    tt.reset_project(False)

    corollary = Corollary(tt)
    if not corollary.alive():
        raise OSError("no answer from Corollary: is the design selected and clocked?")

    print("images on the board:", sorted(f[:-5] for f in os.listdir(FIRMWARE) if f.endswith(".json")))
    fw = Corollary.firmware(FIRMWARE + "/" + name + ".json")
    print("%s: %d words, pins %s" % (fw["name"], len(fw["words"]), fw["pins"]))
    print(fw.get("listing", ""))

    sm = 0
    corollary.load(sm, fw)
    print("read back", corollary.verify(), "values: the chip holds what was loaded")
    if name != "crc_stream":
        return None                                 # loaded and checked; enable it yourself

    # The image sets the CRC-32 polynomial; seed the register, then stream a byte per word.
    corollary.crc_setup(sm, fw["config"]["crcpoly"], 0xFFFFFFFF)
    corollary.enable(1 << sm)
    for byte in message:
        corollary.put(sm, byte)
    # Done when the TX FIFO is empty and the machine stalls for want of another word.
    for _ in range(100):
        if ((corollary.read(Corollary.FSTAT) >> (24 + sm)) & 1
                and corollary.read(Corollary.SM_BASE + 8 * sm + Corollary.EXECCTRL) >> 31):
            break
    else:
        raise OSError("the machine did not finish")
    on_chip = corollary.crc(sm) ^ 0xFFFFFFFF
    print("CRC-32 on the chip 0x%08x, on the host 0x%08x" % (on_chip, crc32(message)))
    return on_chip


if __name__ == "__main__":
    main()
