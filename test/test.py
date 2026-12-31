"""Compare the RTL and Lean model clock by clock.

The Lean model is what our theorems talk about, so we want to see that the Verilog does the same.
Lean plays each scenario (a program, what the host does, and what is on the pins) on the model and
writes down every pin in every clock, the "golden trace" (`lake exe corollary emit`). Here the same
scenario runs on the Verilog in a simulator, and every clock has to agree. There are three kinds of
tests:

* `test_scenario_*` replays the scenarios. The host's reads and writes go through the real SPI port,
  at exactly the clocks that the model assumed. What's connected to the pins (recorded levels, wires
  from pin to pin, an I2C device, a CAN node, an SWD target) is the Python version of the same thing
  in Lean.
* `test_write_timing` checks in which clock a write of the host takes effect, since the scenarios
  rely on it.
* `test_id_register` and `test_spi_*` use the SPI port alone: a plain read, slow and uneven clocks,
  and a transaction that is too long.

When things happen, in clocks of the chip, with T for the period of SCK:

* the transaction starts at row `s`: CS_n low, SCK low, bit 39 on MOSI
* SCK rises for bit `j` at row `s + T/2 + j*T` and falls `T/2` later
* edge `j` acts in the chip three clocks later, in cycle `s + T/2 + j*T + 3`. A write takes effect
  with the 40th edge, and a read takes its word from the FIFO with the 8th.

"Row" `t` is the state after `t` clocks.
"""

import json
import os
from pathlib import Path

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import RisingEdge, FallingEdge, ClockCycles

T = 8                     # the period of SCK in clocks
HALF = T // 2
LAT = 3                   # from an edge at the pad to the clock in which it acts
WRITE_STROBE_OFF = HALF + 39 * T + LAT   # 319 for T = 8
READ_STROBE_OFF = HALF + 7 * T + LAT     # 63 for T = 8
TXN_LEN = 40 * T + 6

ROOT = Path(__file__).resolve().parent.parent
# COROLLARY_SCENARIOS=<dir> takes the scenarios from there and not from the repository, for example
# more random ones that `lake exe corollary fuzz <seed0> <count> <dir>` has written.
SCENARIOS = Path(os.environ.get("COROLLARY_SCENARIOS") or ROOT / "scenarios").resolve()
FIRMWARE = ROOT / "firmware"


# --------------------------------------------------------------------------- environments
class Stimulus:
    """Levels from outside that change at given clocks: `schedule` is a list of (clock, levels of
    the 20 pins). A pin that the chip drives has the chip's level."""
    def __init__(self, schedule):
        assert all(a[0] < b[0] for a, b in zip(schedule, schedule[1:])), \
            "stimulus cycles must be strictly increasing"
        self.schedule = schedule
        self.idx = 0
        self.ext = 0xFFFFF

    def pads(self, cycle, uio_out, uio_oe, uo_out):
        """The levels of the 20 pins in this clock, with what the chip drives. All environments have
        this method."""
        while self.idx < len(self.schedule) and self.schedule[self.idx][0] <= cycle:
            self.ext = self.schedule[self.idx][1]
            self.idx += 1
        ext = self.ext
        pads = 0
        for p in range(20):
            if p < 8 and (uio_oe >> p) & 1:
                lvl = (uio_out >> p) & 1
            elif 8 <= p < 15:
                lvl = (uo_out >> (p - 8)) & 1
            else:
                lvl = (ext >> p) & 1
            pads |= lvl << p
        return pads


def driven_level(uio_out, uio_oe, uo_out, pin):
    """The level of a pin with nothing connected to it: what the chip drives, or 1."""
    if pin < 8:
        return (uio_out >> pin) & 1 if (uio_oe >> pin) & 1 else 1
    if pin < 15:
        return (uo_out >> (pin - 8)) & 1
    return 1


class Loopback:
    """Wires from pin to pin, as `Env.loopback` and `Env.loopbackPulled` in Lean. The pins in `low`
    read 0 as long as nobody drives them."""

    def __init__(self, pairs, low=()):
        assert len({d for _, d in pairs}) == len(pairs), "duplicate loopback destination"
        assert all(0 <= s < 20 and (0 <= d < 8 or 15 <= d < 20) for s, d in pairs), \
            "loopback must target an input-capable GPIO"
        self.dst_of = {d: s for s, d in pairs}
        self.low = set(low)

    def level(self, uio_out, uio_oe, uo_out, src):
        """The level at the start of a wire."""
        if src < 8 and not (uio_oe >> src) & 1 and src in self.low:
            return 0
        return driven_level(uio_out, uio_oe, uo_out, src)

    def pads(self, cycle, uio_out, uio_oe, uo_out):
        pads = 0
        for p in range(20):
            src = self.dst_of.get(p, p)
            pads |= self.level(uio_out, uio_oe, uo_out, src) << p
        return pads


class I2cSlave:
    """A device on the I2C bus, step by step the same as `Corollary.I2cSlave` in
    lean/Corollary/Programs/I2c.lean."""

    def __init__(self, sda, scl, read_data):
        self.sda = sda
        self.scl = scl
        self.read_data = read_data
        self.scl_prev = True
        self.sda_prev = True
        self.active = False
        self.bit_cnt = 0
        self.shift = 0
        self.byte_idx = 0
        self.reading = False
        self.ack_phase = False
        self.read_idx = 0
        self.drive_low = False

    def read_bit(self, bit):
        """Bit `bit` of the byte that the device is sending, the highest first."""
        b = self.read_data[self.read_idx] if self.read_idx < len(self.read_data) else 0xFF
        return (b >> (7 - bit)) & 1 == 1

    def step(self, sda, scl):
        """One clock with these levels of SDA and SCL."""
        if scl and self.scl_prev and self.sda_prev and not sda:
            self.active = True
            self.bit_cnt = 0
            self.shift = 0
            self.byte_idx = 0
            self.reading = False
            self.ack_phase = False
            self.drive_low = False
        elif scl and self.scl_prev and not self.sda_prev and sda:
            self.active = False
            self.drive_low = False
            self.ack_phase = False
        elif not self.active:
            pass
        elif scl and not self.scl_prev:
            if self.ack_phase:
                if self.reading and self.byte_idx > 0 and sda:
                    self.reading = False
            elif self.reading and self.byte_idx > 0:
                self.bit_cnt += 1
            else:
                self.shift = (self.shift * 2 + (1 if sda else 0)) % 256
                self.bit_cnt += 1
        elif not scl and self.scl_prev:
            if self.ack_phase:
                if self.reading and self.byte_idx > 0:
                    self.read_idx += 1
                self.byte_idx += 1
                self.ack_phase = False
                self.bit_cnt = 0
                self.shift = 0
                if self.reading:
                    self.drive_low = not self.read_bit(0)
                else:
                    self.drive_low = False
            elif self.bit_cnt == 8:
                if self.byte_idx == 0:
                    self.reading = self.shift % 2 == 1
                self.ack_phase = True
                self.drive_low = not (self.reading and self.byte_idx > 0)
            elif self.reading and self.byte_idx > 0:
                self.drive_low = not self.read_bit(self.bit_cnt)
        self.scl_prev = scl
        self.sda_prev = sda

    def pads(self, cycle, uio_out, uio_oe, uo_out):
        sda_chip_low = ((uio_oe >> self.sda) & 1) and not ((uio_out >> self.sda) & 1)
        scl_chip_low = ((uio_oe >> self.scl) & 1) and not ((uio_out >> self.scl) & 1)
        sda_lvl = (not sda_chip_low) and (not self.drive_low)
        scl_lvl = not scl_chip_low
        self.step(sda_lvl, scl_lvl)
        sda_now = (not sda_chip_low) and (not self.drive_low)
        pads = 0
        for p in range(20):
            if p == self.sda:
                lvl = 1 if sda_now else 0
            elif p == self.scl:
                lvl = 1 if scl_lvl else 0
            else:
                lvl = driven_level(uio_out, uio_oe, uo_out, p)
            pads |= lvl << p
        return pads


class CanNode:
    """Another node on a CAN bus, step by step the same as `Corollary.CanNode` in
    lean/Corollary/Programs/Can.lean. It follows the frame on CAN_TX, leaves out the stuffed bits
    and pulls the bus to 0 in the ACK slot, to say that the frame has arrived. A frame can only
    start after the bus has been at 1 for seven bit times."""

    def __init__(self, tx, rx, bit_cycles, sample_point):
        self.tx = tx
        self.rx = rx
        self.bit_cycles = bit_cycles
        self.sample_point = sample_point
        self.bus_prev = True
        self.idle = 0
        self.active = False
        self.phase = 0
        self.destuffed = 0
        self.run = 0
        self.last_bit = False
        self.dlc = 0
        self.delim_seen = False
        self.drive_low = False
        self.acks = 0

    def step(self, bus):
        """One clock with this level of the bus."""
        if not self.active:
            idle = self.idle + 1 if bus else 0
            if self.bus_prev and not bus and self.idle >= 7 * self.bit_cycles:
                self.active = True
                self.phase = 0
                self.destuffed = 0
                self.run = 0
                self.last_bit = False
                self.dlc = 0
                self.delim_seen = False
                self.drive_low = False
            self.idle = idle
        else:
            phase = self.phase + 1
            if phase == self.bit_cycles:
                self.phase = 0
                if self.drive_low:
                    self.drive_low = False
                    self.active = False
                    self.acks += 1
                elif self.delim_seen:
                    self.drive_low = True
            elif phase == self.sample_point:
                self.phase = phase
                end_crc = 34 + 8 * min(self.dlc, 8)
                if self.destuffed < end_crc:
                    if self.run == 5:
                        self.run = 1
                        self.last_bit = bus
                    else:
                        if 15 <= self.destuffed < 19:
                            self.dlc = 2 * self.dlc + (1 if bus else 0)
                        if self.run == 0:
                            self.run = 1
                        elif bus == self.last_bit:
                            self.run += 1
                        else:
                            self.run = 1
                        self.last_bit = bus
                        self.destuffed += 1
                elif self.run == 5:
                    self.run = 0
                else:
                    self.delim_seen = True
            else:
                self.phase = phase
        self.bus_prev = bus

    def pads(self, cycle, uio_out, uio_oe, uo_out):
        tx = driven_level(uio_out, uio_oe, uo_out, self.tx) == 1
        self.step(tx and not self.drive_low)
        bus = tx and not self.drive_low
        pads = 0
        for p in range(20):
            if p == self.rx:
                lvl = 1 if bus else 0
            else:
                lvl = driven_level(uio_out, uio_oe, uo_out, p)
            pads |= lvl << p
        return pads

def odd_ones(v, n):
    """Whether the low `n` bits of `v` have an odd number of ones."""
    return sum(v // 2 ** i % 2 for i in range(n)) % 2 == 1


def swd_request_ok(r):
    """Whether the eight bits of an SWD request are well formed: start 1, stop 0, park 1, and an
    even number of ones in the four fields and the parity bit."""
    return r % 2 == 1 and r // 64 % 2 == 0 and r // 128 % 2 == 1 and not odd_ones(r // 2, 5)


class SwdTarget:
    """The chip at the other end of an SWD debug port, step by step the same as
    `Corollary.SwdTarget` in lean/Corollary/Programs/Swd.lean."""

    def __init__(self, swclk, swdio, read_data):
        self.swclk = swclk
        self.swdio = swdio
        self.read_data = read_data
        self.clk_prev = False
        self.phase = 0
        self.bit_cnt = 0
        self.shift = 0
        self.rnw = False
        self.read_idx = 0
        self.drive = False
        self.level = False
        self.requests = []
        self.written = []

    def read_word(self):
        """The word that the target returns next."""
        return self.read_data[self.read_idx] if self.read_idx < len(self.read_data) else 0

    def step(self, clk, swdio):
        """One clock with these levels of SWCLK and SWDIO."""
        if clk and not self.clk_prev:
            if self.phase == 0:
                if not (self.bit_cnt == 0 and not swdio):
                    shift = self.shift + (2 ** self.bit_cnt if swdio else 0)
                    if self.bit_cnt == 7:
                        self.phase = 1
                        self.bit_cnt = 0
                        self.shift = 0
                        self.rnw = shift // 4 % 2 == 1
                        self.requests.append((shift, swd_request_ok(shift)))
                    else:
                        self.shift = shift
                        self.bit_cnt += 1
            elif self.phase == 1:
                self.phase = 2
                self.bit_cnt = 0
                self.drive = True
                self.level = True
            elif self.phase == 2:
                if self.bit_cnt < 2:
                    self.bit_cnt += 1
                    self.level = False
                elif self.rnw:
                    self.phase = 3
                    self.bit_cnt = 0
                    self.level = self.read_word() % 2 == 1
                else:
                    self.phase = 4
                    self.drive = False
            elif self.phase == 3:
                if self.bit_cnt < 31:
                    self.bit_cnt += 1
                    self.level = self.read_word() // 2 ** self.bit_cnt % 2 == 1
                elif self.bit_cnt == 31:
                    self.bit_cnt = 32
                    self.level = odd_ones(self.read_word(), 32)
                else:
                    self.phase = 6
                    self.drive = False
                    self.read_idx += 1
            elif self.phase == 4:
                self.phase = 5
                self.bit_cnt = 0
                self.shift = 0
            elif self.phase == 5:
                if self.bit_cnt < 32:
                    self.shift += 2 ** self.bit_cnt if swdio else 0
                    self.bit_cnt += 1
                else:
                    self.written.append((self.shift, odd_ones(self.shift, 32) == swdio))
                    self.phase = 0
                    self.bit_cnt = 0
                    self.shift = 0
            else:
                self.phase = 0
                self.bit_cnt = 0
                self.shift = 0
        self.clk_prev = clk

    def pads(self, cycle, uio_out, uio_oe, uo_out):
        clk = driven_level(uio_out, uio_oe, uo_out, self.swclk) == 1
        host_drives = (uio_oe >> self.swdio) & 1 == 1
        host_level = (uio_out >> self.swdio) & 1 == 1
        line = host_level if host_drives else (self.level if self.drive else True)
        self.step(clk, line)
        now = host_level if host_drives else (self.level if self.drive else True)
        pads = 0
        for p in range(20):
            if p == self.swdio:
                lvl = 1 if now else 0
            else:
                lvl = driven_level(uio_out, uio_oe, uo_out, p)
            pads |= lvl << p
        return pads


def make_env(desc):
    """What's connected to the pins, from its description in the scenario file."""
    t = desc["type"]
    if t == "stimulus":
        return Stimulus([(c, v) for c, v in desc["schedule"]])
    if t == "loopback":
        return Loopback([(s, d) for s, d in desc["pairs"]], desc.get("low", []))
    if t == "i2c_slave":
        return I2cSlave(desc["sda"], desc["scl"], desc["read"])
    if t == "can_node":
        return CanNode(desc["tx"], desc["rx"], desc["bit_cycles"], desc["sample_point"])
    if t == "swd_target":
        return SwdTarget(desc["swclk"], desc["swdio"], desc["read"])
    raise ValueError(t)


# --------------------------------------------------------------------------- SPI driver
class SpiTxn:
    """One SPI transaction of 40 bits with every edge at a known clock. `pins(row)` returns (sck,
    mosi, cs_n), with rows counted from its start, and `sample(row, miso)` collects MISO at the
    rising edges."""

    def __init__(self, write, addr, value=0):
        self.word = ((1 if write else 0) << 39) | (addr << 32) | (value & 0xFFFFFFFF)
        self.write = write
        self.addr = addr
        self.result = 0
        self.done = False

    def pins(self, r):
        if r >= 40 * T + 4:
            self.done = True
            return 0, 0, 1
        if r >= 40 * T:
            return 0, 0, 0
        j = r // T
        phase = r % T
        bit = (self.word >> (39 - j)) & 1
        sck = 1 if phase >= HALF else 0
        return sck, bit, 0

    def rising_row(self, r):
        """Whether SCK rises in this row."""
        return r % T == HALF and r < 40 * T

    def sample(self, r, miso):
        j = r // T
        if 8 <= j < 40:
            self.result = ((self.result << 1) | miso) & 0xFFFFFFFF


def sig_int(sig):
    """The value of a signal as a number. Bits that are X or Z (unknown, or driven by nobody) are
    remembered in `last_x` and count as zero, so in a gate level run they show up as a difference
    and not as a crash."""
    v = sig.value
    if v.is_resolvable:
        return int(v)
    sig_int.last_x = (str(v), sig._name)
    return int(str(v).replace("x", "0").replace("z", "0").replace("X", "0").replace("Z", "0"), 2)


sig_int.last_x = None


class Harness:
    """The chip in the simulator with its host: at most one SPI transaction at a time, clock by
    clock."""
    def __init__(self, dut):
        self.dut = dut
        self.row = 0
        self.txn = None
        self.txn_start = 0
        self.reads = []

    async def reset(self):
        """Reset the chip for five clocks, with the host's lines at rest."""
        dut = self.dut
        dut.ena.value = 1
        dut.ui_in.value = 0b100      # CS_n high
        dut.uio_in.value = 0
        dut.rst_n.value = 0
        await ClockCycles(dut.clk, 5)
        # let go of reset between two clock edges. The state now is row 0, and the next rising edge
        # makes row 1
        await FallingEdge(dut.clk)
        dut.rst_n.value = 1
        self.row = 0

    def drive(self, pads):
        """Set the inputs for this clock: the SPI pins of the transaction and the levels in `pads`."""
        sck, mosi, cs_n = (0, 0, 1)
        if self.txn is not None and self.row >= self.txn_start:
            r = self.row - self.txn_start
            sck, mosi, cs_n = self.txn.pins(r)
            if self.txn.done:
                self.txn = None
        self.dut.uio_in.value = pads & 0xFF
        self.dut.ui_in.value = ((pads >> 15) & 0x1F) << 3 | (cs_n << 2) | (mosi << 1) | sck

    def sample_miso(self):
        """Take a bit from MISO if SCK rises in this clock."""
        if self.txn is not None and self.row >= self.txn_start:
            r = self.row - self.txn_start
            if self.txn.rising_row(r):
                self.txn.sample(r, sig_int(self.dut.uo_out) & 1)

    def outputs(self):
        """What the chip drives: (uio_out, uio_oe, uo_out without MISO)."""
        return sig_int(self.dut.uio_out), sig_int(self.dut.uio_oe), (sig_int(self.dut.uo_out) >> 1) & 0x7F


def start_row(op):
    """The row at which the transaction has to start, so that it acts in the clock that the model
    assumed."""
    assert op["op"] in ("write", "read"), f"unknown host operation {op['op']}"
    if op["op"] == "write":
        return op["cycle"] - WRITE_STROBE_OFF
    return op["cycle"] - READ_STROBE_OFF


def validate_scenario(sc, golden):
    """Refuse a scenario whose transactions overlap or don't fit, before the simulation starts."""
    assert len(golden["rows"]) == sc["cycles"], "trace length does not match scenario"
    assert all(row[0] == c for c, row in enumerate(golden["rows"])), "invalid trace cycle"
    ops = sc["host"]
    assert all(a["cycle"] < b["cycle"] for a, b in zip(ops, ops[1:])), \
        "host cycles must be strictly increasing"
    previous_end = 0
    for op in ops:
        start = start_row(op)
        assert start >= previous_end, f"overlapping or negative host transaction: {op}"
        assert start + TXN_LEN <= sc["cycles"], f"unfinished host transaction: {op}"
        previous_end = start + TXN_LEN
    expected = [(op["cycle"], op["addr"]) for op in ops if op["op"] == "read"]
    assert [(c, a) for c, a, _ in golden["reads"]] == expected, "missing or extra golden read"
    return ops


async def run_scenario(dut, name):
    """Replay one scenario of the Lean model on the Verilog and compare every clock.

    Row t of the golden trace is the state of the model after t clocks. We look and set the inputs
    at the falling edge of the clock: by then the outputs have settled, and the next rising edge
    sees the new inputs. A write that the model has in cycle c starts at row c - WRITE_STROBE_OFF,
    so that it takes effect at exactly this edge (see the top of this file).
    """
    sc = json.loads((SCENARIOS / f"{name}.json").read_text())
    golden = json.loads((SCENARIOS / f"{name}.trace.json").read_text())
    rows = golden["rows"]
    env = make_env(sc["env"])
    ops = validate_scenario(sc, golden)

    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    h = Harness(dut)
    await h.reset()

    mismatches = []
    read_results = []
    pending = list(ops)
    for cycle in range(sc["cycles"]):
        h.row = cycle
        # does a transaction start now?
        if h.txn is None and pending and start_row(pending[0]) == cycle:
            op = pending.pop(0)
            h.txn = SpiTxn(op["op"] == "write", op["addr"], op.get("val", 0))
            h.txn_start = cycle
            h.txn_op = op
        elif pending and start_row(pending[0]) < cycle:
            raise AssertionError(f"missed start of host op {pending[0]}")

        sig_int.last_x = None
        uio_out, uio_oe, uo_out = h.outputs()
        exp = rows[cycle]
        if sig_int.last_x is not None:
            mismatches.append((cycle, ("X", sig_int.last_x), (exp[1], exp[2], exp[3])))
        elif (uio_out, uio_oe, uo_out) != (exp[1], exp[2], exp[3]):
            mismatches.append((cycle, (uio_out, uio_oe, uo_out), (exp[1], exp[2], exp[3])))
        pads = env.pads(cycle, uio_out, uio_oe, uo_out)
        if pads != exp[4]:
            mismatches.append((cycle, ("pads", pads), ("pads", exp[4])))

        # set the inputs for this clock, then take a bit from MISO if SCK rises
        h.drive(pads)
        h.sample_miso()
        if h.txn is not None and h.txn.done is False and h.txn_op["op"] == "read":
            r = cycle - h.txn_start
            if r == 40 * T:
                read_results.append((h.txn_op["cycle"], h.txn_op["addr"], h.txn.result))
        # the falling edge is where we look and set the inputs (see above)
        await FallingEdge(dut.clk)

    for m in mismatches[:10]:
        dut._log.error(f"cycle {m[0]}: got uio_out/oe/uo_out {m[1]} expected {m[2]}")
    assert not mismatches, f"{len(mismatches)} mismatching cycles out of {sc['cycles']}"

    exp_reads = [(c, a, v) for c, a, v in golden["reads"]]
    dut._log.info(f"reads: {[(c, hex(a), hex(v)) for c, a, v in read_results]}")
    assert read_results == exp_reads, f"reads {read_results} expected {exp_reads}"
    assert not pending, f"host ops never started: {pending}"
    assert h.txn is None, "active host transaction at end of scenario"


@cocotb.test()
async def test_id_register(dut):
    """A plain read of the ID register over SPI."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    h = Harness(dut)
    await h.reset()
    h.txn = SpiTxn(False, 0x0B)
    h.txn_start = 10
    h.txn_op = {"op": "read"}
    result = None
    for cycle in range(10 + TXN_LEN + 4):
        h.row = cycle
        h.drive(0)
        h.sample_miso()
        if h.txn is not None and cycle - h.txn_start == 40 * T:
            result = h.txn.result
        await FallingEdge(dut.clk)
    assert result == 0x434F524F, f"ID register read {result:#x}"


@cocotb.test()
async def test_write_timing(dut):
    """A write that starts at row s has to be visible at row s + WRITE_STROBE_OFF + 1."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    h = Harness(dut)
    await h.reset()
    s = 10
    h.txn = SpiTxn(True, 0x0A, 0x7F00)
    h.txn_start = s
    h.txn_op = {"op": "write"}
    seen = None
    for cycle in range(s + TXN_LEN + 4):
        h.row = cycle
        if seen is None and ((sig_int(dut.uo_out) >> 1) & 0x7F) == 0x7F:
            seen = cycle
        h.drive(0)
        await FallingEdge(dut.clk)
    assert seen == s + WRITE_STROBE_OFF + 1, f"write visible at row {seen}, expected {s + WRITE_STROBE_OFF + 1}"


async def _falling(dut, n):
    """Wait for `n` falling edges of the clock."""
    for _ in range(n):
        await FallingEdge(dut.clk)


def _txn_bits(write, addr, value=0):
    """The 40 bits of a transaction, the highest first."""
    word = (int(write) << 39) | ((addr & 0x7F) << 32) | (value & 0xFFFFFFFF)
    return [(word >> (39 - i)) & 1 for i in range(40)]


async def _bitbang(dut, bits, lo, hi):
    """One SPI transaction with these bits, SCK low for `lo` and high for `hi` clocks per bit,
    without the timing of the harness. Returns MISO as it was just before each rising edge."""
    miso = []
    dut.ui_in.value = 0b000              # CS_n low, SCK low
    for b in bits:
        dut.ui_in.value = b << 1
        await _falling(dut, lo)
        miso.append(sig_int(dut.uo_out) & 1)
        dut.ui_in.value = (b << 1) | 1
        await _falling(dut, hi)
    dut.ui_in.value = 0b000
    await _falling(dut, lo)
    dut.ui_in.value = 0b100              # CS_n high
    await _falling(dut, 8)
    return miso


def _miso_word(miso):
    """The 32-bit word in the bits that `_bitbang` returns."""
    v = 0
    for b in miso[8:40]:
        v = (v << 1) | b
    return v


@cocotb.test()
async def test_spi_slow_odd_periods(dut):
    """The port doesn't need the 8 clocks per SCK period of the harness. This reads and writes with
    an odd period of 13 clocks, and with a long and uneven one, which is what a host in MicroPython
    makes."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    await Harness(dut).reset()
    for lo, hi in ((7, 6), (37, 64)):
        assert _miso_word(await _bitbang(dut, _txn_bits(False, 0x0B), lo, hi)) == 0x434F524F
        await _bitbang(dut, _txn_bits(True, 0x0A, 0x1234 + lo), lo, hi)
        got = _miso_word(await _bitbang(dut, _txn_bits(False, 0x0A), lo, hi))
        assert got == 0x1234 + lo, f"GPIO_OUTINV read {got:#x} at SCK low {lo}, high {hi}"


@cocotb.test(expect_fail=True)
async def test_spi_overlong_transaction(dut):
    """Edges after the fortieth should do nothing, so a second command in the same transaction
    shouldn't be carried out. But the counter in the taped-out Verilog has 6 bits, starts again
    after 64 edges and carries it out. So we expect this test to fail (docs/ISSUES.md R1)."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    await Harness(dut).reset()
    bits = _txn_bits(True, 0x0A, 0x0100) + [0] * 24 + _txn_bits(True, 0x0A, 0x7F00)
    await _bitbang(dut, bits, 4, 4)
    got = _miso_word(await _bitbang(dut, _txn_bits(False, 0x0A), 4, 4))
    assert got == 0x0100, f"GPIO_OUTINV is {got:#x} after an overlong transaction, expected 0x100"


def _make_scenario_test(name):
    """A cocotb test for the scenario with this name."""
    async def _test(dut):
        await run_scenario(dut, name)
    _test.__name__ = f"test_scenario_{name}"
    _test.__qualname__ = _test.__name__
    return cocotb.test()(_test)


_names = sorted(p.stem for p in SCENARIOS.glob("*.json") if not p.name.endswith(".trace.json"))
assert _names, f"no scenarios in {SCENARIOS}"
for _name in _names:
    globals()[f"test_scenario_{_name}"] = _make_scenario_test(_name)
