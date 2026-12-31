"""Try the driver and examples on the fake board in host/fake.

    micropython host/smoke.py        (MicroPython on a PC, the "Unix port"; python3 works too)

The driver is for MicroPython on the demo board, and MicroPython knows only a part of Python. So we
run it, and the three scripts in examples/ as they are, in MicroPython itself. If something isn't in
that part it fails here and not on the board. The board and the chip come from fake_board.py, so
this checks the driver and not the chip. At the end it times register accesses, on the machine that
runs this and not on an RP2350.
"""

import sys
import time

HOST = __file__.rpartition("/")[0] or "."
ROOT = HOST + "/.."
for path in (HOST, HOST + "/fake", ROOT + "/examples"):
    sys.path.insert(0, path)

from fake_board import Board, uart_wire, i2c_bus, crc_stream
from ttboard.demoboard import DemoBoard
from corollary_host import Corollary

FIRMWARE = ROOT + "/firmware"


def firmware(name):
    """The firmware image with this name."""
    return Corollary.firmware(FIRMWARE + "/" + name + ".json")


def raises(error, f, *args):
    """The message of the `error` that `f(*args)` has to raise."""
    try:
        f(*args)
    except error as e:
        return str(e)
    raise AssertionError("no %s from %s%s" % (error.__name__, f.__name__, args))


def driver():
    """Every part of the driver once: loading and reading back, UART, refused programs, a reset of
    the board, I2C with and without a device, USB."""
    board = Board(ui_in=0xA8)
    chip = board.chip
    corollary = Corollary(board)
    assert [getattr(board.pins, "ui_in%d" % i).mode for i in range(8)] == [1] * 3 + [0] * 5
    assert corollary.alive() and corollary.read(Corollary.VERSION) == 3
    assert board.ui_in.value == 0xA8 | 0b100, "ui_in[3..7] must keep their levels"

    # two programs sharing the memory, read back through the third machine
    tx, rx = firmware("uart_tx"), firmware("uart_rx")
    pad = tx["pins"]["tx"]
    rx = Corollary.retarget(rx, in_=pad, jmp=pad)
    corollary.load(1, rx, len(tx["words"]))
    corollary.load(0, tx)
    corollary.set_clkdiv(0, 27)
    corollary.set_clkdiv(1, 27)
    corollary.enable(0b011)
    # program words, five registers per machine, three inversion registers, the enable mask
    assert corollary.verify() == len(tx["words"]) + len(rx["words"]) + 2 * 5 + 3 + 1
    chip.imem[2] ^= 0x10
    assert "program word 2" in raises(OSError, corollary.verify)
    chip.imem[2] ^= 0x10
    chip.peers = [uart_wire(0, 1)]
    for byte in b"Corollary":
        corollary.putc(0, byte)
        assert corollary.getc(1) == byte

    # what cannot be loaded
    assert "GPIO 15" in raises(ValueError, Corollary.retarget, tx, 15, 15, 15)
    assert "GPIO 8" in raises(ValueError, Corollary.retarget, rx, None, None, None, 8, 8)
    fixed = dict(firmware("usb_tx"), origin=0, relocatable=False)
    assert "not relocatable" in raises(ValueError, corollary.load, 2, fixed, 20)
    assert "timeout" in raises(OSError, Corollary(board, timeout_ms=1).get, 2)

    # after a board reset everything comes back
    board.reset_project(True)
    assert "readback differs" in raises(OSError, corollary.verify)
    corollary.restore()
    assert corollary.verify() and chip.enable == 0b011

    # I2C: there is a device at 0x42 and none at 0x43
    corollary.enable(0)
    i2c, table = firmware("i2c"), firmware("set_scl_sda")["words"]
    corollary.load(2, i2c, 32 - len(i2c["words"]))
    chip.peers = [i2c_bus(2, {0x42: [0x11, 0x22, 0x33]})]
    corollary.enable(0b100)
    assert corollary.i2c_write(2, table, 0x42, [1, 2, 3, 4, 5]) == [1, 2, 3, 4, 5]
    assert corollary.i2c_read(2, table, 0x42, 3) == [0x11, 0x22, 0x33]
    assert "NAK" in raises(OSError, corollary.i2c_write, 2, table, 0x43, [1])
    corollary.i2c_recover(2)
    assert corollary.i2c_write(2, table, 0x42, []) == []

    # USB: the functions that make packets, the queue, and a received packet
    board.reset_project(True)
    corollary = Corollary(board)
    chip.peers = []
    corollary.usb_setup(firmware("usb_tx"), firmware("usb_edge"), firmware("usb_nrzi"))
    assert len(Corollary.usb_token_words(Corollary.USB_SETUP, 0, 0)) == 3
    assert len(Corollary.usb_handshake_words(Corollary.USB_ACK)) == 2
    corollary.usb_token(Corollary.USB_IN, 5, 1)
    assert chip.tx[0] == Corollary.usb_token_words(Corollary.USB_IN, 5, 1) and chip.pc[0] == 4
    assert "62 bits" in raises(ValueError, corollary.usb_send, Corollary.USB_DATA0, [1, 2, 3, 4])
    assert Corollary.usb_decode([0x80, 0x2D, 0x01, 0xE8]) == (Corollary.USB_SETUP, [1, 0], True)
    assert Corollary.usb_decode([0x80, 0xD2]) == (Corollary.USB_ACK, [], True)
    # as the decoder leaves a packet: whole words in its RX FIFO, the rest in the top of its ISR
    chip.rx[2], chip.irq = [0xE8012D80], 1 << 2     # SYNC, SETUP, address 1, endpoint 0, CRC5
    assert corollary.usb_receive() == (Corollary.USB_SETUP, [1, 0], True)
    chip.isr[2], chip.isr_count[2], chip.irq = 0xD280 << 16, 16, 1 << 2     # SYNC, ACK
    assert corollary.usb_receive() == (Corollary.USB_ACK, [], True)


def examples():
    """The three scripts in examples/, with a peer that plays the other side."""
    import uart_hello, i2c_scan, load_firmware
    board = DemoBoard.board = Board()
    for module in (uart_hello, i2c_scan, load_firmware):
        module.FIRMWARE = FIRMWARE
    board.chip.peers = [uart_wire(0, 1)]
    assert uart_hello.main("Hello\n") == "Hello\n"
    assert board.shuttle.enabled == "tt_um_robertboy18_corollary" and board.clock_hz == 25000000
    board.chip.peers = [i2c_bus(0, {0x3C: [0], 0x50: [0]})]
    assert i2c_scan.main() == [0x3C, 0x50]
    board.chip.peers = [crc_stream(0)]
    assert load_firmware.main() == 0xCBF43926
    assert load_firmware.main("crc_stream", b"Corollary") == load_firmware.crc32(b"Corollary")


def timing(accesses=2000):
    """How many port accesses a register access takes, and how long that is on this machine."""
    board = Board()
    corollary = Corollary(board)
    ui, uo = board.ui_in, board.uo_out
    ticks = time.ticks_us if hasattr(time, "ticks_us") else lambda: int(time.monotonic() * 1e6)
    for name, access, cost in (("read", lambda: corollary.read(Corollary.ID), (83, 1, 32)),
                               ("write", lambda: corollary.write(Corollary.IRQ, 0), (83, 1, 0))):
        start = (ui.writes, ui.reads, uo.reads)
        access()
        assert (ui.writes - start[0], ui.reads - start[1], uo.reads - start[2]) == cost
        t0 = ticks()
        for _ in range(accesses):
            access()
        us = (time.ticks_diff(ticks(), t0) if hasattr(time, "ticks_diff") else ticks() - t0) / accesses
        print("register %s: %d ui_in writes, %d ui_in read, %d uo_out reads, %.1f us" % ((name,) + cost + (us,)))
    print("times are for this machine and the stand-in board, not an RP2350")


driver()
examples()
timing()
print("smoke run passed on", sys.implementation.name, ".".join(str(v) for v in sys.implementation.version[:3]))
