"""Run the driver and examples without hardware. test/test_unit.py uses Python,
while host/smoke.py uses desktop MicroPython.

`Board` has the parts of the Tiny Tapeout SDK's DemoBoard that the driver and the examples use:
`ui_in.value`, `uo_out.value` (it counts the reads and writes), `pins.ui_inN.mode`, `pins.IN`,
`shuttle.<design>.enable()`, `clock_project_PWM` and `reset_project`.

`Chip` is the chip as the host sees it: the SPI port bit by bit (mode 0, 40 bits, MISO changes on
falling edges) and the registers of docs/REGISTERS.md with the widths that the Verilog stores. It
doesn't execute programs. The FIFOs are lists, and a "peer" function plays a program together with
the device on its pins, word by word: `uart_wire`, `i2c_bus` and `crc_stream` below. So this checks
the driver and not the chip. host/test_host_rtl.py runs the same driver on the Verilog.
"""


class Port:
    """One 8-bit port of the board; `.value` as in the SDK."""

    def __init__(self, get, put=None):
        self._get, self._put = get, put
        self.reads = self.writes = 0

    @property
    def value(self):
        self.reads += 1
        return self._get()

    @value.setter
    def value(self, v):
        self.writes += 1
        self._put(int(v))


class Pin:
    """A pin of the microcontroller, of which the driver only uses the mode."""
    def __init__(self, mode):
        self.mode = mode


class Pins:
    """The pins as `tt.pins` has them."""
    IN, OUT = 0, 1

    def __init__(self):
        # In the ASIC_RP_CONTROL mode every ui_in pin is an output of the microcontroller.
        for i in range(8):
            setattr(self, "ui_in%d" % i, Pin(self.OUT))


class Design:
    """One design on the Tiny Tapeout chip, which can be selected."""
    def __init__(self, shuttle, name):
        self.shuttle, self.name = shuttle, name

    def enable(self):
        """Select this design, as the shuttle's chip does."""
        self.shuttle.enabled = self.name


class Shuttle:
    """All the designs on the chip, by name. A shuttle is one round of Tiny Tapeout: many designs
    that share a chip."""
    enabled = None

    def __getattr__(self, name):
        """Every name is a design here, so the driver finds the one that it asks for."""
        return Design(self, name)


class Chip:
    """The registers and FIFOs of the chip, and its SPI port."""
    ID, VERSION = 0x434F524F, 3
    # The reset values, and how many bits are stored, of CLKDIV, EXECCTRL, SHIFTCTRL, -, -, PINCTRL,
    # CRCPOLY and CRC.
    RESET = (1, 0x3E0, 0xC, 0, 0, 0x14000000, 0, 0)
    BITS = (16, 21, 17, 0, 0, 32, 32, 32)

    def __init__(self):
        self.peers = []
        self.reset()

    def reset(self):
        """The registers as they are after a reset."""
        self.imem = [0] * 32
        self.cfg = [list(self.RESET) for _ in range(3)]
        self.pc, self.stalled = [0] * 3, [0] * 3
        self.isr, self.isr_count, self.osr_count = [0] * 3, [0] * 3, [32] * 3
        self.tx, self.rx = [[], [], []], [[], [], []]
        self.execs = [[], [], []]            # every instruction the host injected
        self.enable = self.irq = self.fdebug = self.gpio_in = 0
        self.inv = {0x09: 0, 0x0A: 0, 0x0D: 0}
        self._sck, self._count, self._shift, self._rdata, self.miso = 0, 0, 0, 0, 0

    # ------------------------------------------------------------------ SPI port
    def ui_in(self, v):
        """New levels on ui_in: bit 0 is SCK, bit 1 MOSI and bit 2 CS_n."""
        sck, mosi, cs_n = v & 1, (v >> 1) & 1, (v >> 2) & 1
        if cs_n:
            self._count = self._shift = 0
        elif sck and not self._sck:
            self._shift = (self._shift << 1) | mosi
            self._count += 1
            if self._count == 8 and not self._shift & 0x80:
                self._rdata = self.read(self._shift & 0x7F)
            if self._count == 40 and (self._shift >> 39) & 1:
                self.write((self._shift >> 32) & 0x7F, self._shift & 0xFFFFFFFF)
        elif self._sck and not sck:
            self.miso = (self._rdata >> (39 - self._count)) & 1 if 8 <= self._count < 40 else 0
        self._sck = sck

    # ------------------------------------------------------------------ registers
    def read(self, a):
        """What the host reads at register address `a`."""
        if a == 0x00:
            return self.enable
        if a == 0x01:
            v = 0x08000800                   # the slot without a machine: both FIFOs empty
            for m in range(3):
                v |= (len(self.rx[m]) == 4) << m | (not self.rx[m]) << (8 + m)
                v |= (len(self.tx[m]) == 4) << (16 + m) | (not self.tx[m]) << (24 + m)
            return v
        if a == 0x02:
            return self.fdebug
        if a == 0x03:
            return sum((len(self.tx[m]) | len(self.rx[m]) << 4) << (8 * m) for m in range(3))
        if a == 0x04:
            return self.irq
        if a == 0x06:
            return self.gpio_in ^ self.inv[0x0D]
        if a in self.inv:
            return self.inv[a]
        if a == 0x0B:
            return self.ID
        if a == 0x0C:
            return self.VERSION
        if 0x14 <= a < 0x17:
            if self.rx[a - 0x14]:
                return self.rx[a - 0x14].pop(0)
            self.fdebug |= 1 << (8 + a - 0x14)
            return 0
        if 0x20 <= a < 0x40:
            m, reg = (a >> 3) & 3, a & 7
            if m == 3:
                return (self.RESET[:3] + (32 << 16, self.imem[0]) + self.RESET[5:])[reg]
            if reg == 3:
                return self.pc[m] | self.isr_count[m] << 8 | self.osr_count[m] << 16
            if reg == 4:
                return self.imem[self.pc[m]]
            return self.cfg[m][reg] | (self.stalled[m] << 31 if reg == 1 else 0)
        return 0

    def write(self, a, v):
        """The host writes `v` to register address `a`. After that every peer gets its turn."""
        if a == 0x00:
            self.enable = v & 0xF
            for m in range(3):
                if (v >> (4 + m)) & 1:       # restart
                    self.stalled[m] = self.isr[m] = self.isr_count[m] = self.cfg[m][7] = 0
                    self.osr_count[m] = 32
        elif a == 0x02:
            self.fdebug &= ~v
        elif a == 0x04:
            self.irq &= ~v
        elif a == 0x05:
            self.irq |= v & 0xFF
        elif a in self.inv:
            self.inv[a] = v & {0x09: 0xFF, 0x0A: 0x7FFF, 0x0D: 0xFFFFF}[a]
        elif 0x10 <= a < 0x13:
            if len(self.tx[a - 0x10]) < 4:
                self.tx[a - 0x10].append(v)
            else:
                self.fdebug |= 1 << (16 + a - 0x10)
        elif 0x20 <= a < 0x38:
            m, reg = (a >> 3) & 3, a & 7
            if reg == 3:
                self.pc[m] = v & 31
            elif reg == 4:
                self.exec(m, v & 0xFFFF)
            else:
                self.cfg[m][reg] = v & ((1 << self.BITS[reg]) - 1)
        elif 0x40 <= a < 0x60:
            self.imem[a - 0x40] = v & 0xFFFF
        for peer in self.peers:
            peer(self)

    def exec(self, m, word):
        """The host writes an instruction to SMn_INSTR. The three that the driver itself uses do
        something here: a `jmp` without a condition, `pull noblock` and `push`. All others are only
        recorded."""
        self.execs[m].append(word)
        if word & 0xFFE0 == 0:
            self.pc[m] = word & 31
        elif word == 0x8080:
            if self.tx[m]:
                self.tx[m].pop(0)
            self.osr_count[m] = 0
        elif word == 0x8000:
            if len(self.rx[m]) < 4:
                self.rx[m].append(self.isr[m])
            self.isr[m] = self.isr_count[m] = 0


class Board:
    """What the driver gets as `tt`."""
    def __init__(self, chip=None, ui_in=0):
        self.chip = chip or Chip()
        self.pins = Pins()
        self.shuttle = Shuttle()
        self.clock_hz = 0
        self._ui = ui_in
        self.ui_in = Port(lambda: self._ui, self._drive)
        self.uo_out = Port(lambda: self.chip.miso)
        self.waveform = None                 # set to a list to record every ui_in write

    def _drive(self, v):
        """Put these levels on `ui_in`, and keep them for the waveform if somebody wants it."""
        self._ui = v & 0xFF
        if self.waveform is not None:
            self.waveform.append(self._ui)
        self.chip.ui_in(self._ui)

    def clock_project_PWM(self, hz):
        """Remember the clock that the driver asks for."""
        self.clock_hz = hz

    def reset_project(self, put_in_reset):
        """Put the chip in reset, or let go."""
        if put_in_reset:
            self.chip.reset()


# ---------------------------------------------------------------------- peers
def uart_wire(tx_sm, rx_sm):
    """The output of uart_tx on machine `tx_sm`, wired to the input of uart_rx on machine `rx_sm`:
    every byte sent arrives at the top of a received word."""
    def step(chip):
        while (chip.enable >> tx_sm) & 1 and chip.tx[tx_sm]:
            byte = chip.tx[tx_sm].pop(0) & 0xFF
            if (chip.enable >> rx_sm) & 1 and len(chip.rx[rx_sm]) < 4:
                chip.rx[rx_sm].append(byte << 24)
    return step


def i2c_bus(sm, devices):
    """The I2C program of the pico-examples on machine `sm`, with `devices` on the bus: a dict from
    7-bit address to the bytes that this device returns when it's read.

    It follows the program's records, 16 bits in the top half of each TX word. A record with a count
    says that injected instructions follow (START, STOP). Any other record is a byte with its final
    and NAK bits. The byte comes back in the RX FIFO, and a NAK that nobody expected raises the
    machine's interrupt flag and stops it, as `irq wait` does.
    """
    state = {"skip": 0, "address": True, "target": None, "reading": False, "sent": 0}

    def step(chip):
        if not (chip.enable >> sm) & 1:
            state["skip"] = 0
            return
        if (chip.irq >> sm) & 1:
            return
        while chip.tx[sm]:
            record = chip.tx[sm].pop(0) >> 16
            if state["skip"]:
                state["skip"] -= 1
                state["address"] = True
            elif record >> 10:
                state["skip"] = (record >> 10) + 1
            else:
                data, final, nak = (record >> 1) & 0xFF, (record >> 9) & 1, record & 1
                if state["address"]:
                    state["target"] = devices.get(data >> 1)
                    state["reading"], state["sent"], state["address"] = data & 1, 0, False
                    acked = state["target"] is not None
                elif state["reading"]:
                    data &= state["target"][state["sent"] % len(state["target"])]
                    state["sent"] += 1
                    acked = not nak
                else:
                    acked = state["target"] is not None
                chip.rx[sm].append(data)
                if not acked and not final:
                    chip.irq |= 1 << sm
                    return
        chip.stalled[sm] = 1                 # waiting at entry_point for the next record

    return step


def crc_stream(sm):
    """The program crc_stream on machine `sm`. The low bits of every TX word go through the CRC
    unit, the lowest first, as many as the pull threshold in SHIFTCTRL says. This is the form of the
    CRC that shifts right (docs/ISA.md, "CRC unit")."""
    def step(chip):
        while (chip.enable >> sm) & 1 and chip.tx[sm]:
            word, crc, poly = chip.tx[sm].pop(0), chip.cfg[sm][7], chip.cfg[sm][6]
            for i in range((chip.cfg[sm][2] >> 9) & 31 or 32):
                crc = (crc >> 1) ^ poly if (crc ^ (word >> i)) & 1 else crc >> 1
            chip.cfg[sm][7] = crc
            chip.stalled[sm] = 1
    return step
