"""Connect the pico-examples Manchester transmitter and receiver in RTL simulation.
Neither program ships with the chip.

tools/pio2corollary.py has converted them without a change (tools/examples/manchester.sh wrote the
two JSON files next to this one). They are loaded and used through host/corollary_host.py and the
chip's SPI port, in the same way as in main() of pico-examples' manchester_encoding.c: queue three
words, enable both machines, and read the three words back from the receiver. TX is GPIO 0 (uio[0])
and RX is GPIO 1 (uio[1]), with a wire from one to the other that is low while nobody drives it.

    cd test && PYTHONPATH=../tools/examples make COCOTB_TEST_MODULES=test_manchester

One bit takes 12 clocks at divider 1, so this is 2.08 Mbit/s with a clock of 25 MHz.
"""

import os

import cocotb
from cocotb.clock import Clock
from cocotb.task import bridge

from test import Harness, Loopback
from test_driver import Corollary, SpiCorollary

HERE = os.path.dirname(os.path.abspath(__file__))
TX_SM, RX_SM = 0, 1
WORDS = [0, 0x0FF0A55A, 0x12345678]


@cocotb.test()
async def test_manchester_loopback(dut):
    """Three words go out and come back."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    harness = Harness(dut)
    await harness.reset()
    tx = Corollary.firmware(os.path.join(HERE, "manchester_tx.json"))
    rx = Corollary.firmware(os.path.join(HERE, "manchester_rx.json"))
    wire = Loopback([(tx["pins"]["tx"], rx["pins"]["rx"])], low=[tx["pins"]["tx"]])
    corollary = SpiCorollary(harness, wire)
    assert await bridge(corollary.read)(Corollary.ID) == Corollary.ID_VALUE
    # the transmitter first, because its setup drives the line low before the receiver starts to wait
    await bridge(corollary.load)(TX_SM, tx)
    await bridge(corollary.load)(RX_SM, rx, len(tx["words"]))
    for word in WORDS:
        await bridge(corollary.put)(TX_SM, word)
    await bridge(corollary.enable)(1 << TX_SM | 1 << RX_SM)
    received = [await bridge(corollary.get)(RX_SM) for _ in WORDS]
    assert received == WORDS, [hex(w) for w in received]
    # no RX stall, RX underflow or TX overflow. (TX stall is set, because the transmitter runs dry)
    assert await bridge(corollary.read)(Corollary.FDEBUG) & 0x000F0F0F == 0
