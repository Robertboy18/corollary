"""Test the I2C driver against RTL with a Python device on the pins.
Only register access goes through the simulated SPI port here. For the slower test
with the unmodified driver, see host/test_host_rtl.py."""

import sys

import cocotb
from cocotb.task import bridge, resume
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge

from test import FIRMWARE, ROOT, TXN_LEN, Harness, I2cSlave, SpiTxn

sys.path.insert(0, str(ROOT / "host"))
import corollary_host
from corollary_host import Corollary

CLOCKS_PER_MS = 25_000      # the driver's timeouts count simulated time at the board's 25 MHz


class ObservedSlave(I2cSlave):
    """The I2C device of the harness, which also remembers the bytes it has received and doesn't
    acknowledge byte number `nak_byte`."""
    def __init__(self, sda, scl):
        super().__init__(sda, scl, [])
        self.received = []
        self.nak_byte = None

    def step(self, sda, scl):
        ack_before = self.ack_phase
        super().step(sda, scl)
        if self.ack_phase and not ack_before and (self.byte_idx == 0 or not self.reading):
            self.received.append(self.shift)
        if self.ack_phase and self.byte_idx == self.nak_byte:
            self.drive_low = False


class SpiCorollary(Corollary):
    """The driver with its register access replaced: one transaction of the harness for each, while
    `slave` is on the other pins."""
    def __init__(self, harness, slave):
        self.harness, self.slave = harness, slave
        corollary_host._now_ms = lambda: harness.row // CLOCKS_PER_MS
        super().__init__(None, timeout_ms=10)

    def _apply(self):
        pass

    @resume
    async def _txn(self, write, addr, value=0):
        h = self.harness
        txn = SpiTxn(write, addr, value)
        h.txn, h.txn_start = txn, h.row
        for _ in range(TXN_LEN):
            pads = self.slave.pads(h.row, *h.outputs())
            h.drive(pads)
            h.sample_miso()
            await FallingEdge(h.dut.clk)
            h.row += 1
        assert h.txn is None
        return txn.result


async def setup(dut, retarget=False, name="i2c"):
    """Start the clock, reset the chip, load an I2C program into machine 1 and connect a device to
    its pins. Returns the driver, the device and the instructions for START and STOP."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    h = Harness(dut)
    await h.reset()
    fw = Corollary.firmware(FIRMWARE / f"{name}.json")
    if retarget:
        fw = Corollary.retarget(fw, out=0, set_=0, side=1, in_=0, jmp=0)
    # the device is on the pins that the firmware names
    slave = ObservedSlave(fw["pins"]["sda"], fw["pins"]["scl"])
    driver = SpiCorollary(h, slave)
    await bridge(driver.load)(1, fw)
    await bridge(driver.enable)(2)
    return driver, slave, Corollary.firmware(FIRMWARE / "set_scl_sda.json")["words"]


@cocotb.test()
async def test_driver_i2c_lengths(dut):
    """Writes and reads of 0 to 16 bytes, so also more than the FIFOs hold."""
    driver, slave, table = await setup(dut)
    for n in (0, 1, 4, 5, 16):
        data = [(i * 37 + n) & 255 for i in range(n)]
        slave.received = []
        assert await bridge(driver.i2c_write)(1, table, 0x42, data) == data
        assert slave.received == [0x84] + data
        assert not slave.active, "write returned before STOP"
        slave.received = []
        slave.read_data, slave.read_idx = data, 0
        assert await bridge(driver.i2c_read)(1, table, 0x42, n) == data
        assert slave.received == [0x85]
        assert not slave.active, "read returned before STOP"


@cocotb.test()
async def test_driver_i2c_fast(dut):
    """The program for fast mode on the pins of the Tiny Tapeout I2C Pmod (SCL on uio[2], SDA on
    uio[3])."""
    driver, slave, table = await setup(dut, name="i2c_fast")
    assert (slave.scl, slave.sda) == (2, 3)
    for n in (1, 4):
        data = [(i * 53 + n) & 255 for i in range(n)]
        slave.received = []
        assert await bridge(driver.i2c_write)(1, table, 0x42, data) == data
        assert slave.received == [0x84] + data
        assert not slave.active, "write returned before STOP"
        slave.received = []
        slave.read_data, slave.read_idx = data, 0
        assert await bridge(driver.i2c_read)(1, table, 0x42, n) == data
        assert slave.received == [0x85]
        assert not slave.active, "read returned before STOP"


@cocotb.test()
async def test_driver_i2c_retarget(dut):
    """The same program on other pins, with `retarget`."""
    driver, slave, table = await setup(dut, retarget=True)
    data = [0x00, 0xFF, 0x81, 0x42, 0x5A]
    assert await bridge(driver.i2c_write)(1, table, 0x42, data) == data
    assert slave.received == [0x84] + data
    assert not slave.active


@cocotb.test()
async def test_driver_i2c_nak_recovery(dut):
    """If the device doesn't acknowledge, the driver says so, and after `i2c_recover` the next
    transfer works."""
    driver, slave, table = await setup(dut)
    for byte in (0, 1):  # no answer to the address, and none to the last byte
        slave.nak_byte = byte
        try:
            await bridge(driver.i2c_write)(1, table, 0x42, [0xA5])
        except OSError as error:
            assert "NAK" in str(error)
        else:
            assert False, "NAK was ignored"
        slave.nak_byte = None
        await bridge(driver.i2c_recover)(1)
        slave.received = []
        assert await bridge(driver.i2c_write)(1, table, 0x42, [0x5A]) == [0x5A]
        assert slave.received == [0x84, 0x5A]
        assert not slave.active
