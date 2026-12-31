"""Run the host driver and examples against simulated RTL.

test/test_driver.py replaces the driver's register access with one that knows the clock. Here
nothing in host/corollary_host.py is replaced. `RtlBoard` is the `tt` object, every write of `ui_in`
moves the three SPI pins of the simulated chip and lets some clocks pass, and `uo_out` reads the
pads. The scripts in examples/ run as they are, since `DemoBoard.get()` gives them this board.

It's a cocotb module (cocotb is a library for tests of Verilog in Python). Run it from test/,
because it uses the harness there:

    make COCOTB_TEST_MODULES=test_host_rtl PYTHONPATH=../host
"""

import sys
import zlib

import cocotb
from cocotb.clock import Clock
from cocotb.task import bridge, resume
from cocotb.triggers import FallingEdge

from test import FIRMWARE, HALF, ROOT, Harness, I2cSlave, Loopback, sig_int

for _path in ("host", "host/fake", "examples"):
    sys.path.insert(0, str(ROOT / _path))
import corollary_host
from corollary_host import Corollary
from fake_board import Port, Shuttle
from ttboard.demoboard import DemoBoard
import uart_hello, i2c_scan, load_firmware

CLOCKS_PER_MS = 25_000      # the driver's timeouts count simulated time at the board's 25 MHz


class RtlBoard:
    """`tt` on the simulated chip. A write of ui_in sets SCK, MOSI and CS_n and then lets HALF
    clocks pass, which gives SCK the period of eight clocks that the port needs (docs/REGISTERS.md).
    The other pads follow `env` in every clock, as in the scenario tests. ui_in[3..7] are inputs of
    the microcontroller here, so the bits written there go nowhere."""

    def __init__(self, harness, env):
        self.h, self.env = harness, env
        self.pins = None
        self.shuttle = Shuttle()
        self.clock_hz = None
        self.ui_in = Port(self._levels, self._drive)
        self.uo_out = Port(self._outputs)

    async def clocks(self, n, spi):
        """Let `n` clocks pass, with `spi` on the three SPI pins and `env` on the other pads."""
        h = self.h
        for _ in range(n):
            pads = self.env.pads(h.row, *h.outputs())
            h.dut.uio_in.value = pads & 0xFF
            h.dut.ui_in.value = ((pads >> 15) & 0x1F) << 3 | spi
            await FallingEdge(h.dut.clk)
            h.row += 1

    @resume
    async def _drive(self, value):
        """Put these levels on the SPI pins for half a period of SCK."""
        await self.clocks(HALF, value & 0b111)

    @resume
    async def _levels(self):
        """The levels on `ui_in`."""
        return sig_int(self.h.dut.ui_in)

    @resume
    async def _outputs(self):
        """The levels on `uo_out`."""
        return sig_int(self.h.dut.uo_out)

    def clock_project_PWM(self, hz):
        """Remember the clock that the driver asks for."""
        self.clock_hz = hz

    @resume
    async def reset_project(self, put_in_reset):
        """Put the chip in reset, or let go, and wait two clocks."""
        self.h.dut.rst_n.value = 0 if put_in_reset else 1
        await self.clocks(2, 0b100)


class AddressedSlave(I2cSlave):
    """The I2C device of the harness, but it answers only its own address."""

    def __init__(self, sda, scl, address):
        super().__init__(sda, scl, [])
        self.address = address

    def step(self, sda, scl):
        super().step(sda, scl)
        if self.ack_phase and self.byte_idx == 0 and self.shift >> 1 != self.address:
            self.active = self.ack_phase = self.drive_low = False


async def board(dut, env):
    """Start the clock, reset the chip, and put a board with it where the examples look for one."""
    cocotb.start_soon(Clock(dut.clk, 40, unit="ns").start())
    h = Harness(dut)
    await h.reset()
    tt = DemoBoard.board = RtlBoard(h, env)
    corollary_host._now_ms = lambda: h.row // CLOCKS_PER_MS
    for example in (uart_hello, i2c_scan, load_firmware):
        example.FIRMWARE = str(FIRMWARE)
    return tt


def firmware(name):
    """The firmware image with this name."""
    return Corollary.firmware(FIRMWARE / (name + ".json"))


@cocotb.test()
async def test_host_bitbang_and_readback(dut):
    """Registers through the real `_txn`, then `verify` and `read_program`, on the Verilog."""
    tt = await board(dut, Loopback([]))

    def run():
        corollary = Corollary(tt)
        assert corollary.alive() and corollary.read(Corollary.VERSION) == 3
        reads, writes = tt.ui_in.reads, tt.ui_in.writes
        corollary.write(Corollary.GPIO_OUTINV, 0x7FFF)
        assert (tt.ui_in.writes - writes, tt.ui_in.reads - reads) == (83, 1)
        assert corollary.read(Corollary.GPIO_OUTINV) == 0x7FFF and tt.uo_out.value >> 1 == 0x7F
        corollary.write(Corollary.GPIO_OUTINV, 0)

        rx = firmware("uart_rx")                    # jumps, a wrap and an entry to move
        corollary.load(0, rx, 11)
        corollary.set_clkdiv(0, 27)
        corollary.enable(0b100)                     # readback must pick an idle machine: 0
        base = Corollary.SM_BASE + Corollary.ADDR
        entry = corollary.read(base) & 31
        assert corollary.verify() == len(rx["words"]) + 5 + 3 + 1
        assert corollary.read(base) & 31 == entry, "program counter not put back"
        assert corollary.verify(via=1) == len(rx["words"]) + 9
        back = corollary.read_program(1, 11, len(rx["words"]))
        assert [w for w in back if w >> 13] == [w for w in rx["words"] if w >> 13]
        assert [w & 31 for w in back if not w >> 13] == [(w & 31) + 11 for w in rx["words"] if not w >> 13]
        assert corollary.read_program(1, 0, 11) == [0] * 11  # never written: the reset value

        # verify finds a word and a register that aren't what was loaded
        corollary.write(Corollary.IMEM + 13, back[2] ^ 0x0100)
        try:
            corollary.verify()
            raise AssertionError("verify missed a changed program word")
        except OSError as error:
            assert "1 of 18 values, first program word 13" in str(error), error
        corollary.write(Corollary.IMEM + 13, back[2])
        corollary.write(Corollary.SM_BASE + Corollary.SHIFTCTRL, 0)
        try:
            corollary.verify()
            raise AssertionError("verify missed a changed register")
        except OSError as error:
            assert "first register 0x22" in str(error), error
        corollary.write(Corollary.SM_BASE + Corollary.SHIFTCTRL, rx["config"]["shiftctrl"])
        assert corollary.verify() == 18

        # an injected instruction that can't finish hides the memory, so reading back refuses
        corollary.exec(1, 0x80A0)                   # pull block, on an empty FIFO
        instr = Corollary.SM_BASE + 8 + Corollary.INSTR
        assert corollary.read(instr) == 0x80A0
        try:
            corollary.read_program(1, 11)
            raise AssertionError("read through a stalled machine")
        except ValueError as error:
            assert "stalled" in str(error)
        corollary.restart(1)
        assert corollary.read_program(1, 11, 2) == back[:2]

    await bridge(run)()


@cocotb.test()
async def test_example_uart_hello(dut):
    """examples/uart_hello.py: a transmitter and a receiver on the same pad."""
    tt = await board(dut, Loopback([]))
    assert await bridge(uart_hello.main)("Corollary\n") == "Corollary\n"
    assert tt.shuttle.enabled == "tt_um_robertboy18_corollary" and tt.clock_hz == 25_000_000


@cocotb.test()
async def test_uart_burst_with_the_host_away(dut):
    """How much does uart_rx hold while the host isn't reading? Four bytes in the RX FIFO, and a
    fifth in the shift register, which waits at `push`. A sixth right behind them is lost. FDEBUG's
    RX stall flag is set once the fifth byte has had to wait."""
    tt = await board(dut, Loopback([]))

    def run():
        corollary = Corollary(tt)
        tx, rx = firmware("uart_tx"), firmware("uart_rx")
        pad = tx["pins"]["tx"]
        corollary.load(1, Corollary.retarget(rx, in_=pad, jmp=pad), len(tx["words"]))
        corollary.load(0, tx)
        for sm in (0, 1):
            corollary.set_clkdiv(sm, 27)            # 115740 baud, 2160 core clocks per byte
        corollary.enable(0b011)
        for burst in (b"Four", b"Hello", b"Hello!"):
            for byte in burst:
                corollary.putc(0, byte)             # the TX FIFO keeps the line busy
            while not (corollary.read(Corollary.FSTAT) >> 24) & 1:
                pass
            for _ in range(16):                     # the last byte, then an idle line
                corollary.read(Corollary.FSTAT)
            waited = (corollary.read(Corollary.FDEBUG) >> 1) & 1
            corollary.write(Corollary.FDEBUG, 1 << 1)
            received = []
            while not corollary.rx_empty(1):
                received.append(corollary.getc(1))
            assert bytes(received) == burst[:5], received
            assert waited == (len(burst) > 4), "RX stall flag after %d bytes" % len(burst)

    await bridge(run)()


@cocotb.test()
async def test_example_i2c_scan(dut):
    """examples/i2c_scan.py finds the one device on the bus, and recovers after each address that
    nobody answers."""
    pins = firmware("i2c")["pins"]
    await board(dut, AddressedSlave(pins["sda"], pins["scl"], 0x42))
    assert await bridge(i2c_scan.main)(range(0x41, 0x45)) == [0x42]


@cocotb.test()
async def test_example_load_firmware(dut):
    """examples/load_firmware.py: read the program back, then the CRC-32 of a message in the CRC
    unit."""
    await board(dut, Loopback([]))
    assert await bridge(load_firmware.main)() == 0xCBF43926 == zlib.crc32(b"123456789")
    message = b"Corollary runs protocols as firmware."
    assert await bridge(load_firmware.main)("crc_stream", message) == zlib.crc32(message)
