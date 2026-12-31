"""MicroPython driver for the Tiny Tapeout demo board.
Load programs and move FIFO words over SPI. Use `verify` to check readback.
Includes helpers for UART, SPI, I2C and low-speed USB.

    from ttboard.demoboard import DemoBoard
    tt = DemoBoard.get()
    tt.shuttle.tt_um_robertboy18_corollary.enable()
    tt.clock_project_PWM(25_000_000)        # the SDK switches to a 100 MHz system clock, / 4
    tt.reset_project(True); tt.reset_project(False)
    corollary = Corollary(tt)
    print(hex(corollary.read(Corollary.ID)))  # 0x434f524f
    corollary.load(0, Corollary.firmware("firmware/uart_tx.json"))
    corollary.verify()                      # read the program and its registers back
    corollary.enable(0b0001)
    corollary.putc(0, ord("A"))

There are complete scripts in `examples/`, and `docs/REGISTERS.md` has the register map.

The pins. The chip's SPI port is on ui_in[0..2] (SCK, MOSI, CS_n) and uo_out[0] (MISO). On the demo
board these are ordinary pins of the microcontroller, an RP2350 or, on older boards, an RP2040. We
set them one by one through the SDK (Tiny Tapeout's MicroPython library), so it doesn't matter which
pins of the microcontroller they are. The driver only changes these three inputs. ui_in[3..7] are
the chip's input-only GPIOs 15 to 19, which PS/2, the USB receiver, JTAG TDO and CAN RX read. The
SDK's ASIC_RP_CONTROL mode makes every ui_in an output of the microcontroller, so the constructor
turns those five back into inputs, and a Pmod can drive them. To drive one from the microcontroller,
for a loopback test, make it an output again after constructing Corollary
(`tt.pins.ui_in5.mode = tt.pins.OUT`) and set it with `tt.ui_in[5] = 1` between register accesses.
Each access reads the five levels once and keeps them.

The clock. The RP2350 runs at 150 MHz by default, and 25 MHz is a sixth of that (on the RP2040 it's
a fifth of 125 MHz). `clock_project_PWM` doesn't rely on this. It goes down from 133 MHz in steps of
1 MHz until an even divider gives exactly the frequency we asked for, and switches the
microcontroller to that system clock: 100 MHz / 4 for 25 MHz, and 96 MHz / 4 for the 24 MHz that the
USB programs want (`_get_best_rp2040_freq` in the SDK's demoboard.py).

The speed. One register access is 83 writes of the ui_in port and one read of it, and reading a
register adds 32 reads of uo_out (`_txn`). Everything the host sees goes through such accesses, so
they limit how much we can stream through the FIFOs, which have four words each.

Losing power. The chip is off while another design is selected, and then all its registers are lost.
After the board has been reset, `Corollary.restore()` writes the latest programs, dividers, CRC
settings, GPIO inversions and enables again. `Corollary.alive()` says whether the chip still answers
with its ID.
"""

import json
import time


def _now_ms():
    """Milliseconds of a clock that only goes forward, under MicroPython and under ordinary Python."""
    return time.ticks_ms() if hasattr(time, "ticks_ms") else int(time.monotonic() * 1000)


def _elapsed_ms(start):
    """Milliseconds since `start`. MicroPython's counter wraps around, which `ticks_diff` takes care
    of."""
    now = _now_ms()
    return time.ticks_diff(now, start) if hasattr(time, "ticks_diff") else now - start

try:
    from ttboard.demoboard import DemoBoard  # noqa: F401
except ImportError:
    pass


class Corollary:
    """One Corollary chip on a demo board, and what this object has written to it."""
    # The register addresses (docs/REGISTERS.md).
    CTRL, FSTAT, FDEBUG, FLEVEL, IRQ, IRQ_FORCE = 0x00, 0x01, 0x02, 0x03, 0x04, 0x05
    GPIO_IN, GPIO_OUT, GPIO_OE, GPIO_OEINV, GPIO_OUTINV, ID, VERSION = 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C
    GPIO_ININV = 0x0D
    TXF, RXF, SM_BASE, IMEM = 0x10, 0x14, 0x20, 0x40
    # The registers of machine n, counted from SM_BASE + 8 * n.
    CLKDIV, EXECCTRL, SHIFTCTRL, ADDR, INSTR, PINCTRL, CRCPOLY, CRC = 0, 1, 2, 3, 4, 5, 6, 7
    ID_VALUE = 0x434F524F

    def __init__(self, tt, timeout_ms=1000):
        if timeout_ms <= 0:
            raise ValueError("timeout_ms must be positive")
        self.tt = tt
        self.timeout_ms = timeout_ms
        self._release_inputs()
        self._apply()
        # Cache the expected state for `restore` after reset and for `verify`.
        self._loads = []
        self._gpio_inv = {}
        self._enabled = 0
        self._config_writes = {}

    def _release_inputs(self):
        """Make ui_in[3..7] inputs of the microcontroller, so that a Pmod can drive them."""
        pins = getattr(self.tt, "pins", None)
        if pins is None:
            return
        for i in range(3, 8):
            getattr(pins, "ui_in%d" % i).mode = pins.IN

    def _apply(self):
        """Put the SPI port at rest: CS_n (ui_in[2]) high, SCK and MOSI low, the other five bits
        kept."""
        self.tt.ui_in.value = (int(self.tt.ui_in.value) & 0xF8) | 0b100

    def _txn(self, write, addr, value=0):
        """One access of 40 bits, in SPI mode 0, by setting the pins one by one: ui_in[0] is SCK,
        ui_in[1] MOSI and ui_in[2] CS_n.

        That is 83 writes of ui_in (CS_n low, two for each bit, SCK low, CS_n high) and one read of
        ui_in for the levels of bits 3..7, which every write repeats. Reading a register adds 32
        reads of uo_out[0] (MISO). The word goes out a byte at a time so that the inner loop works
        on small integers.
        """
        ui, uo = self.tt.ui_in, self.tt.uo_out
        keep = int(ui.value) & 0xF8
        ui.value = keep                                  # CS_n low, SCK low
        result = 0
        for shift in (32, 24, 16, 8, 0):
            if shift == 32:
                byte = (0x80 if write else 0) | (addr & 0x7F)
            else:
                byte = (value >> shift) & 0xFF
            got = 0
            for i in range(7, -1, -1):
                low = keep | (((byte >> i) & 1) << 1)
                ui.value = low                           # SCK low, MOSI set
                ui.value = low | 1                       # SCK high: the chip samples MOSI
                if shift != 32 and not write:
                    got = (got << 1) | (int(uo.value) & 1)
            result = (result << 8) | got
        ui.value = keep                                  # SCK low
        ui.value = keep | 0b100                          # CS_n high
        return result

    def write(self, addr, value):
        """Write a 32-bit register of the chip."""
        self._txn(True, addr, value)

    def read(self, addr):
        """Read a 32-bit register of the chip."""
        return self._txn(False, addr)

    def alive(self):
        """Whether the chip answers with its ID, so whether it is selected, has power and gets a
        clock."""
        return self.read(self.ID) == self.ID_VALUE

    def restore(self):
        """Write everything again after a reset: the programs, dividers, CRC settings, inversions
        and enables. The CRC starts again from the value given to `crc_setup`. What was in the
        FIFOs, and a transfer that was under way, are lost."""
        loads, inv, enabled = list(self._loads), dict(self._gpio_inv), self._enabled
        settings = dict(self._config_writes)
        self.enable(0)
        self._loads = []
        for sm, fw, origin in loads:
            self.load(sm, fw, origin)
        for addr, v in inv.items():
            self.set_gpio_inv(addr, v)
        for addr, v in settings.items():
            self.write(addr, v)
        self._config_writes = settings
        self.enable(enabled)

    # ------------------------------------------------------------------ programs
    # The three inversion registers, which all machines share: (field in the firmware, address,
    # number of pins).
    _INV = (("oe_inv", GPIO_OEINV, 8), ("out_inv", GPIO_OUTINV, 15), ("in_inv", GPIO_ININV, 20))
    # How many bits each machine register stores (src/tt_um_robertboy18_corollary.sv). The rest
    # reads as zero.
    _CFG_BITS = {CLKDIV: 16, EXECCTRL: 21, SHIFTCTRL: 17, PINCTRL: 32, CRCPOLY: 32}

    def _image(self, sm, fw, origin):
        """What loading `fw` into machine `sm` at `origin` puts on the chip: the words of the
        program, the machine's registers as (address, value) pairs, and the address where the
        program starts. A firmware file is written for the origin that it names (0 if it names
        none). At another origin the jump targets, the wrap bounds and the start move by the
        difference, as in `Firmware.at` in lean/Corollary/Programs.lean."""
        delta = origin - fw.get("origin", 0)
        words = [(w & ~0x1F) | ((w + delta) & 0x1F) if w >> 13 == 0 else w for w in fw["words"]]
        cfg, base = fw["config"], self.SM_BASE + 8 * sm
        bottom, top = (fw["wrap"][0] + delta) % 32, (fw["wrap"][1] + delta) % 32
        regs = [(base + self.CLKDIV, cfg["clkdiv"]),
                (base + self.EXECCTRL, (cfg["execctrl"] & ~0x3FF) | (top << 5) | bottom),
                (base + self.SHIFTCTRL, cfg["shiftctrl"]),
                (base + self.PINCTRL, cfg["pinctrl"]),
                (base + self.CRCPOLY, cfg.get("crcpoly", 0))]
        entry = (fw["entry"] + delta) % 32 if "entry" in fw else bottom
        return words, regs, entry

    def _loaded(self, sm):
        """The (firmware, origin) that machine `sm` was loaded with last, or None."""
        for machine, fw, origin in self._loads:
            if machine == sm:
                return fw, origin
        return None

    def load(self, sm, fw, origin=None):
        """Load a firmware dict (the contents of firmware/*.json) into machine `sm`, with its first
        word at program address `origin`. If no origin is given, it's the one that the firmware
        names, or 0.

        At another origin the jump targets and wrap bounds move with the program, so two programs
        can share the memory. A program with "relocatable": false takes program addresses from data
        (`out pc`, `mov pc`), so it only runs at its own origin and any other one is a ValueError.
        So is a pin whose pad can't do what the program needs (`check_pins`). The machine has to be
        stopped first. Loading doesn't empty its FIFOs.
        """
        self._check_sm(sm)
        if self._enabled & (1 << sm):
            raise ValueError("disable the machine before loading firmware")
        home = fw.get("origin", 0)
        if origin is None:
            origin = home
        if origin != home and not fw.get("relocatable", True):
            raise ValueError("%s is not relocatable: it runs only at origin %d, not %d"
                             % (fw.get("name", "firmware"), home, origin))
        if not fw["words"] or not 0 <= origin <= 32 - len(fw["words"]):
            raise ValueError("firmware must fit in the 32-word instruction memory")
        for other_sm, other, other_origin in self._loads:
            if other_sm != sm and max(origin, other_origin) < min(
                    origin + len(fw["words"]), other_origin + len(other["words"])):
                raise ValueError("firmware overlaps another loaded program")
        self.check_pins(fw)
        # Only change this program’s pins. Reject conflicts on shared pins.
        def owned(image):
            mask = sum(1 << p for p in set(image.get("pins", {}).values()))
            return mask | image.get("oe_inv", 0) | image.get("out_inv", 0) | image.get("in_inv", 0)

        inversions = []
        old = (self._loaded(sm) or ({},))[0]
        for field, addr, width in self._INV:
            mask = (owned(fw) | owned(old)) & ((1 << width) - 1)
            desired = fw.get(field, 0)
            for other_sm, other, _ in self._loads:
                if other_sm == sm:
                    continue
                shared = owned(fw) & owned(other) & ((1 << width) - 1)
                if (desired ^ other.get(field, 0)) & shared:
                    raise ValueError("incompatible inversion on a shared GPIO")
                # A pin of the old program may still belong to another machine.
                keep = owned(other) & ~owned(fw)
                mask &= ~keep
            value = (self._gpio_inv.get(addr, 0) & ~mask) | desired
            if mask or value:
                inversions.append((addr, value))
        # Keep later edits to the caller’s dictionary out of this copy.
        fw = json.loads(json.dumps(fw))
        words, regs, entry = self._image(sm, fw, origin)
        for a, w in enumerate(words):
            self.write(self.IMEM + origin + a, w)
        base = self.SM_BASE + 8 * sm
        init_pc = fw.get("init_pinctrl")
        for addr, value in regs:
            self.write(addr, init_pc if addr == base + self.PINCTRL and init_pc is not None else value)
        for addr, value in inversions:
            self.set_gpio_inv(addr, value)
        for instr in fw.get("init", []):
            self.write(base + self.INSTR, instr)
        if init_pc is not None:
            self.write(base + self.PINCTRL, fw["config"]["pinctrl"])
        self.write(base + self.ADDR, entry)
        self._config_writes = {a: v for a, v in self._config_writes.items()
                               if not base <= a < base + 8}
        self._loads = [l for l in self._loads if l[0] != sm] + [(sm, fw, origin)]

    def read_program(self, via, addr, count=1):
        """`count` words of program memory from address `addr`, read through machine `via`.

        The host can't address this memory for reading, but SMn_INSTR reads the instruction that a
        machine is about to execute. In a stopped machine with nothing injected, that's the word at
        its program counter, and SMn_ADDR sets the counter. At the end we put the machine's own
        counter back, and nothing else on the chip changes.
        """
        self._check_sm(via)
        base = self.SM_BASE + 8 * via
        if (self._enabled | self.read(self.CTRL)) & (1 << via):
            raise ValueError("program memory is read through a disabled machine")
        if self.read(base + self.EXECCTRL) >> 31:
            raise ValueError("machine %d is stalled on an instruction; restart it first" % via)
        pc = self.read(base + self.ADDR) & 31
        words = []
        for a in range(addr, addr + count):
            self.write(base + self.ADDR, a & 31)
            words.append(self.read(base + self.INSTR) & 0xFFFF)
        self.write(base + self.ADDR, pc)
        return words

    def verify(self, via=None):
        """Read back what `load`, `set_clkdiv`, `crc_setup`, `set_gpio_inv` and `enable` wrote, and
        compare: every word of every loaded program, CLKDIV, EXECCTRL, SHIFTCTRL, PINCTRL and
        CRCPOLY of each loaded machine, the GPIO inversions and the enable mask. Returns how many
        values it has compared. If one is different it raises an OSError that names the first.

        The program words are read through machine `via` (`read_program`), by default the first one
        that is stopped and not stalled, so there has to be one. A machine that was stopped between
        an `out exec` or `mov exec` and the instruction it injected shows that instruction at every
        address, and then the comparison fails (unless every word of the program is that one). If it
        ran such a program, call `restart(via)` first. The CRC registers, the FIFOs and the pins
        change all the time, so they aren't compared.
        """
        if via is None:
            via = next((m for m in (0, 1, 2) if not self._enabled & (1 << m)
                        and not self.read(self.SM_BASE + 8 * m + self.EXECCTRL) >> 31), None)
            if via is None:
                raise ValueError("verify reads program memory through a machine that is disabled "
                                 "and not stalled: disable one, or restart a disabled one")
        checks = []      # (what, value written, value read, bits the register stores)
        for sm, fw, origin in self._loads:
            words, regs, _ = self._image(sm, fw, origin)
            got = self.read_program(via, origin, len(words))
            checks += [("program word %d" % (origin + a), w, got[a], 16) for a, w in enumerate(words)]
            for addr, value in regs:
                checks.append(("register 0x%02x" % addr, self._config_writes.get(addr, value),
                               self.read(addr), self._CFG_BITS[addr & 7]))
        for field, addr, width in self._INV:
            if addr in self._gpio_inv:
                checks.append((field, self._gpio_inv[addr], self.read(addr), width))
        checks.append(("enable mask", self._enabled, self.read(self.CTRL), 4))
        bad = ["%s: wrote 0x%x, read 0x%x" % (what, want & ((1 << n) - 1), got & ((1 << n) - 1))
               for what, want, got, n in checks if (want ^ got) & ((1 << n) - 1)]
        if bad:
            raise OSError("readback differs in %d of %d values, first %s" % (len(bad), len(checks), bad[0]))
        return len(checks)

    # GPIO 0..7 are bidirectional, 8..14 output only, 15..19 input only.
    # GPIO 20..31 don’t exist. A program that only releases a pin can use an input.
    # See docs/PROTOCOLS.md for the pad mapping.
    _CAN = {"an input": lambda p: p < 8 or 15 <= p < 20,
            "an output": lambda p: p < 15,
            "released": lambda p: not 8 <= p < 15,
            "switched between input and output": lambda p: p < 8}

    @staticmethod
    def pin_name(p):
        """The name of GPIO `p` for an error message, with the pad that it is on."""
        if p < 8:
            return "GPIO %d (uio[%d], bidirectional)" % (p, p)
        if p < 15:
            return "GPIO %d (uo_out[%d], output only)" % (p, p - 7)
        if p < 20:
            return "GPIO %d (ui_in[%d], input only)" % (p, p - 12)
        return "GPIO %d (not connected)" % p

    @staticmethod
    def pin_uses(fw):
        """What the instructions of a program want from its pins, as (role, pins, instruction)
        triples with the roles of `_CAN`. The words of the program are read with PINCTRL, and the
        init words with `init_pinctrl` if there is one.

        `in pins`, `wait gpio`, `wait pin` and `jmp pin` need inputs. `out pins`, `mov pins`,
        `set pins` and side-set need outputs. `set pindirs` and side-set to pin directions drive a
        pin or let go of it, depending on the bit they write, and `out pindirs` does whatever the
        data says. GPIO_OEINV swaps the two directions, but only on GPIO 0..7, where a pad can do
        both, so we don't have to look at it.

        Two things are left out: `mov` from `pins`, which reads all 32 pins at once, and
        instructions that arrive as data through `out exec` or `mov exec`.
        """
        ec, uses = fw["config"]["execctrl"], []

        def scan(words, pc):
            def group(shift, count):
                return tuple((((pc >> shift) & 31) + i) % 32 for i in range(count))

            def directions(pins, value, source):
                for i, p in enumerate(pins):
                    add("an output" if (value >> i) & 1 else "released", (p,), source)

            def add(role, pins, source):
                if pins and (role, pins, source) not in uses:
                    uses.append((role, pins, source))

            outs, sets = group(0, (pc >> 20) & 63), group(5, (pc >> 26) & 7)
            # The side-set field as in `splitDs` of lean/Corollary/SM.lean: a bit on top that says
            # whether there is a side-set (if it's optional), then the data, then the delay.
            side_bits = min(pc >> 29, 5)
            sides, optional = group(10, side_bits), (ec >> 15) & 1
            delay_bits = max((4 if optional else 5) - side_bits, 0)
            for w in words:
                op, arg, n = w >> 13, (w >> 5) & 7, w & 31
                if side_bits and (not optional or (w >> 12) & 1):
                    value = ((w >> 8) & 31) >> delay_bits
                    if (ec >> 16) & 1:
                        directions(sides, value, "side-set to pin directions")
                    else:
                        add("an output", sides, "side-set")
                if op == 0 and arg == 6:
                    add("an input", ((ec >> 10) & 31,), "jmp pin")
                elif op == 1 and arg & 3 == 0:
                    add("an input", (n,), "wait gpio")
                elif op == 1 and arg & 3 == 1:
                    add("an input", group(15, n + 1)[n:], "wait pin")
                elif op == 2 and arg == 0:
                    add("an input", group(15, n or 32), "in pins")
                elif op == 3 and arg == 0:
                    add("an output", outs, "out pins")
                elif op == 3 and arg == 4:
                    add("switched between input and output", outs, "out pindirs")
                elif op == 5 and arg == 0:
                    add("an output", outs, "mov pins")
                elif op == 7 and arg == 0:
                    add("an output", sets, "set pins")
                elif op == 7 and arg == 4:
                    directions(sets, n, "set pindirs")

        scan(fw["words"], fw["config"]["pinctrl"])
        init_pc = fw.get("init_pinctrl")
        scan(fw.get("init", []), fw["config"]["pinctrl"] if init_pc is None else init_pc)
        return uses

    @staticmethod
    def check_pins(fw):
        """Raise a ValueError that names the pin and the role if a program wants something from a
        pin (`pin_uses`) that its pad can't do, or inverts a pin that has no bit in the inversion
        register.

        An output has to be on GPIO 0..14, a pin that changes its direction on 0..7, and a pin that
        the program lets go of can't be on 8..14, which are always driven. An input instruction has
        to read at least one of GPIO 0..7 and 15..19. A read of 8..14 gives the chip's own output
        register and not a pad, and 20..31 read as zero. A program with "feedback": true says that
        it watches the chip's own outputs. It may read GPIO 8..14, and if it lets go of one of them
        that only means that it doesn't drive it.
        """
        for role, pins, source in Corollary.pin_uses(fw):
            fed = fw.get("feedback") and role in ("an input", "released")
            ok = [Corollary._CAN[role](p) or bool(fed and 8 <= p < 15) for p in pins]
            if not (any(ok) if role == "an input" else all(ok)):
                raise ValueError("%s cannot be %s (%s)" % (Corollary.pin_name(pins[ok.index(False)]), role, source))
        for field, _, width in Corollary._INV:
            p = width
            while fw.get(field, 0) >> p:
                if (fw[field] >> p) & 1:
                    raise ValueError("%s has no bit in %s" % (Corollary.pin_name(p), field))
                p += 1

    @staticmethod
    def retarget(fw, out=None, set_=None, side=None, in_=None, jmp=None, pin_map=None,
                 feedback=None):
        """A copy of a firmware on other pins, with the pins in `wait gpio` and the inversion masks
        moved too.

        The keywords `out`, `set_`, `side`, `in_` and `jmp` give new first pins for the groups, and
        then all named pins have to move by the same distance. For anything else give a `pin_map`
        {old pin: new pin}. Pins that are next to each other because an instruction uses them as a
        group have to stay that way. The result has to pass `check_pins`. `feedback=True` says that
        the copy watches the chip's own outputs on GPIO 8..14 on purpose.
        """
        new = json.loads(json.dumps(fw))
        cfg = dict(fw["config"])
        pc, ec = cfg["pinctrl"], cfg["execctrl"]
        requested = [(pc & 31, out), ((pc >> 5) & 31, set_),
                     ((pc >> 10) & 31, side), ((pc >> 15) & 31, in_),
                     ((ec >> 10) & 31, jmp)]
        if pin_map is None:
            deltas = {v - old for old, v in requested if v is not None}
            if len(deltas) > 1:
                raise ValueError("nonuniform retargeting requires pin_map")
            delta = next(iter(deltas), 0)
            pins = set(fw.get("pins", {}).values())
            pins.update(old for old, v in requested if v is not None)
            for word in fw["words"] + fw.get("init", []):
                if word >> 13 == 1 and (word >> 5) & 3 == 0:
                    pins.add(word & 31)
            for field, _, width in Corollary._INV:
                pins.update(p for p in range(width) if (fw.get(field, 0) >> p) & 1)
            pin_map = {p: p + delta for p in pins}
        else:
            pin_map = dict(pin_map)
        if any(not 0 <= p < 20 or not 0 <= q < 20 for p, q in pin_map.items()):
            raise ValueError("retargeted pins must be virtual GPIO 0..19")
        used = set(fw.get("pins", {}).values()) | set(pin_map)
        if len({pin_map.get(p, p) for p in used}) != len(used):
            raise ValueError("retargeting aliases distinct pins")
        for old, v in requested:
            if v is not None and pin_map.get(old, old) != v:
                raise ValueError("pin_map disagrees with requested base")

        def move_group(base, count):
            """The new first pin of a group of `count` pins, which have to stay next to each other."""
            target = pin_map.get(base, base)
            if any(pin_map.get((base + i) % 32, (base + i) % 32) != (target + i) % 32
                   for i in range(count)):
                raise ValueError("retargeting breaks a contiguous pin group")
            return target

        def move_pc(value):
            """A PINCTRL word with the first pin of each group moved."""
            result = value
            for shift, count in ((0, (value >> 20) & 63), (5, (value >> 26) & 7),
                                 (10, (value >> 29) & 7), (15, 1)):
                base = (value >> shift) & 31
                target = move_group(base, count) if count else base
                result = (result & ~(31 << shift)) | (target << shift)
            return result

        in_base = (pc >> 15) & 31
        def move_word(word):
            """An instruction with the pin inside it moved, if it has one (`wait gpio`), after a
            check that the group it reads stays together."""
            if word >> 13 == 1:
                src, idx = (word >> 5) & 3, word & 31
                if src == 0:
                    return (word & ~31) | pin_map.get(idx, idx)
                if src == 1:
                    move_group(in_base, idx + 1)
            if word >> 13 == 2 and (word >> 5) & 7 == 0:
                move_group(in_base, (word & 31) or 32)
            if word >> 13 == 5 and word & 7 == 0:
                # `mov` from `pins` sees all pins at once (the SPI target reads CS_n this way), so
                # every named pin has to keep its distance from the first input pin.
                delta = pin_map.get(in_base, in_base) - in_base
                if any((q - p - delta) % 32 for p, q in pin_map.items()):
                    raise ValueError("MOV PINS requires a uniform translation of declared pins")
            return word

        new["words"] = [move_word(w) for w in fw["words"]]
        new["init"] = [move_word(w) for w in fw.get("init", [])]
        cfg["pinctrl"] = move_pc(pc)
        cfg["execctrl"] = (ec & ~(31 << 10)) | (pin_map.get((ec >> 10) & 31, (ec >> 10) & 31) << 10)
        if fw.get("init_pinctrl") is not None:
            new["init_pinctrl"] = move_pc(fw["init_pinctrl"])
        for field, _, width in Corollary._INV:
            new[field] = sum(1 << pin_map.get(p, p) for p in range(width) if (fw.get(field, 0) >> p) & 1)
        new["pins"] = {name: pin_map.get(p, p) for name, p in fw.get("pins", {}).items()}
        new.pop("listing", None)  # the assembly listing names the old pins
        new["config"] = cfg
        if feedback is not None:
            new["feedback"] = feedback
        Corollary.check_pins(new)
        return new

    @staticmethod
    def firmware(path):
        """Read a firmware file, for example firmware/uart_tx.json."""
        with open(path) as f:
            return json.load(f)

    def set_clkdiv(self, sm, div):
        """Let machine `sm` do one execution cycle every `div` clocks."""
        self._check_sm(sm)
        if not 1 <= div <= 65535:
            raise ValueError("divider must be in 1..65535")
        addr = self.SM_BASE + 8 * sm + self.CLKDIV
        self.write(addr, div)
        self._config_writes[addr] = div

    def exec(self, sm, word):
        """Have machine `sm` execute one instruction, given as its 16-bit word, now."""
        self.write(self.SM_BASE + 8 * sm + self.INSTR, word)

    def set_gpio_inv(self, addr, value):
        """Write one of the three GPIO inversion registers. `restore` writes it again."""
        if addr not in (self.GPIO_OEINV, self.GPIO_OUTINV, self.GPIO_ININV):
            raise ValueError("not a GPIO inversion register")
        self.write(addr, value)
        self._gpio_inv[addr] = value

    def enable(self, mask):
        """Switch on the machines whose bits are set in `mask`, and stop the others."""
        if mask & ~7:
            raise ValueError("this build has state machines 0..2")
        self.write(self.CTRL, mask)
        self._enabled = mask

    def restart(self, sm):
        """Restart machine `sm` and its clock divider, for example when it's stuck in an
        instruction."""
        self.write(self.CTRL, (self.read(self.CTRL) & 0xF) | (1 << (4 + sm)) | (1 << (8 + sm)))

    # ------------------------------------------------------------------ FIFOs
    @staticmethod
    def _check_sm(sm):
        """Refuse the number of a machine that the chip doesn't have."""
        if sm not in (0, 1, 2):
            raise ValueError("state machine must be 0, 1 or 2")

    def _check_wait(self, start, what, i2c_sm=None):
        """Called while waiting for `what`: raise an OSError when the time is up or, for I2C, as
        soon as the machine has raised its flag for a missing acknowledge."""
        if i2c_sm is not None and self.read(self.IRQ) & (1 << i2c_sm):
            raise OSError("I2C NAK")
        if _elapsed_ms(start) >= self.timeout_ms:
            raise OSError("timeout waiting for " + what)

    def tx_full(self, sm):
        """Whether there is no room in the FIFO to machine `sm`."""
        return (self.read(self.FSTAT) >> (16 + sm)) & 1

    def rx_empty(self, sm):
        """Whether machine `sm` has no word for us."""
        return (self.read(self.FSTAT) >> (8 + sm)) & 1

    def put(self, sm, word, _i2c=False):
        """Give machine `sm` a word. Waits for room in the FIFO."""
        self._check_sm(sm)
        start = _now_ms()
        while self.tx_full(sm):
            self._check_wait(start, "TX space", sm if _i2c else None)
        self._check_wait(start, "TX space", sm if _i2c else None)
        self.write(self.TXF + sm, word)

    def get(self, sm, _i2c=False):
        """Take the next word from machine `sm`. Waits until there is one."""
        self._check_sm(sm)
        start = _now_ms()
        while self.rx_empty(sm):
            self._check_wait(start, "RX data", sm if _i2c else None)
        self._check_wait(start, "RX data", sm if _i2c else None)
        return self.read(self.RXF + sm)

    # ------------------------------------------------------------------ CRC unit
    def crc_setup(self, sm, poly, init):
        """The polynomial of machine `sm`'s CRC, a checksum that the chip computes along the way,
        and the value it starts with. The polynomial is bit-reversed for a program that shifts
        right, and aligned to bit 31 for one that shifts left."""
        self._check_sm(sm)
        base = self.SM_BASE + 8 * sm
        self.write(base + self.CRCPOLY, poly)
        self.write(base + self.CRC, init)
        self._config_writes[base + self.CRCPOLY] = poly
        self._config_writes[base + self.CRC] = init

    def crc(self, sm):
        """The CRC of machine `sm` so far."""
        return self.read(self.SM_BASE + 8 * sm + self.CRC)

    # ------------------------------------------------------------------ protocol helpers
    def putc(self, sm, byte):
        """UART transmitter: send one byte."""
        self.put(sm, byte & 0xFF)

    def getc(self, sm):
        """UART receiver: the next byte. It's at the top of the word, because the program shifts
        right."""
        return (self.get(sm) >> 24) & 0xFF

    def spi_xfer(self, sm, byte):
        """SPI controller with frames of 8 bits: send a byte and return the byte that came back."""
        self.put(sm, (byte & 0xFF) << 24)
        return self.get(sm) & 0xFF

    @staticmethod
    def i2c_data(data, final=False, nak=True):
        """The FIFO word for one byte on the I2C bus. `nak` is the ninth bit. With a 1 the program
        lets go of the line, so that the device can acknowledge what we write, or to tell it that we
        have read enough. `final` says that a missing acknowledge after this byte isn't an error."""
        return (((1 if final else 0) << 9) | ((data & 0xFF) << 1) | (1 if nak else 0)) << 16

    @staticmethod
    def i2c_header(n):
        """The FIFO word that says that `n` + 1 instructions follow, which the program executes one
        by one."""
        return (n & 0x3F) << 26

    def i2c_write(self, sm, table, addr, data):
        """Write bytes to the device at `addr`: START, the address, the bytes, STOP. Returns the
        bytes as they were on the wire. Raises an OSError if the device doesn't acknowledge or
        nothing happens for too long, and then `i2c_recover` is the next step.

        `table` is the four words of firmware/set_scl_sda.json, the instructions that make START and
        STOP. We take each byte back before we send the next one, so a transfer can be longer than
        the FIFOs, which have four words.
        """
        return self._i2c_transfer(sm, table, addr, [self.i2c_data(b) for b in data], False)

    def i2c_read(self, sm, table, addr, n):
        """Read `n` bytes from the device at `addr`. `table` is as for `i2c_write`."""
        if n < 0:
            raise ValueError("read length must be nonnegative")
        words = [self.i2c_data(0xFF, final=i == n - 1, nak=i == n - 1) for i in range(n)]
        return self._i2c_transfer(sm, table, addr, words, True)

    def _i2c_transfer(self, sm, table, addr, words, reading):
        """One transfer, writing or reading: START and the address, then the words of the data one
        by one, then STOP."""
        self._check_sm(sm)
        if not 0 <= addr < 128 or len(table) != 4:
            raise ValueError("I2C needs a 7-bit address and four START/STOP instructions")
        if not self._enabled & (1 << sm):
            raise ValueError("enable the I2C state machine before transferring")
        image = self._loaded(sm)
        if image is None:
            raise ValueError("load I2C firmware through this object first")
        entry = self._image(sm, *image)[2]
        instr = lambda i: table[i] << 16
        for w in [self.i2c_header(1), instr(2), instr(0),
                  self.i2c_data((addr << 1) | int(reading))]:
            self.put(sm, w, _i2c=True)
        self.get(sm, _i2c=True)  # address echo
        result = []
        for w in words:
            self.put(sm, w, _i2c=True)
            result.append(self.get(sm, _i2c=True) & 0xFF)
        for w in [self.i2c_header(2), instr(0), instr(2), instr(3)]:
            self.put(sm, w, _i2c=True)
        # The program is done when it stalls at its entry point, where it waits for the next record.
        start = _now_ms()
        base = self.SM_BASE + 8 * sm
        while True:
            self._check_wait(start, "I2C STOP", sm)
            empty = (self.read(self.FSTAT) >> (24 + sm)) & 1
            stalled = self.read(base + self.EXECCTRL) >> 31
            pc = self.read(base + self.ADDR) & 31
            if empty and stalled and pc == entry:
                self._check_wait(start, "I2C STOP", sm)
                return result

    def i2c_recover(self, sm):
        """After a transfer that went wrong: throw it away, let go of both lines and load the
        program again."""
        self._check_sm(sm)
        image = self._loaded(sm)
        if image is None or image[0].get("init_pinctrl") is None:
            raise ValueError("load I2C firmware with initialization metadata first")
        enabled = self._enabled
        settings = dict(self._config_writes)
        self.enable(enabled & ~(1 << sm))
        base = self.SM_BASE + 8 * sm
        self.write(base + self.SHIFTCTRL, 0)  # or autopull would take words in the background
        for _ in range(4):
            self.exec(sm, 0x8080)  # pull noblock: takes a word if one is left in the TX FIFO
            if not self.rx_empty(sm):
                self.read(self.RXF + sm)
        self.restart(sm)
        self.write(self.IRQ, 1 << sm)
        self.load(sm, *image)
        for addr, value in settings.items():
            if base <= addr < base + 8:
                self.write(addr, value)
        self._config_writes = settings
        self.enable(enabled)

    # ------------------------------------------------------------------ USB low speed
    # Three machines do USB, with a 24 MHz clock: usb_tx at address 0 on machine 0, usb_edge at 5 on
    # machine 1 and usb_nrzi at 22 on machine 2 (lean/Corollary/Programs/Usb.lean). The receiver
    # turns the line into bytes on the chip. For what we send, the host works out the checksum, the
    # bit stuffing and the levels, here. `usb_words` and `usb_data_words` do what `usbDataSymbols`
    # and `usbTxCodeWords` do there.
    USB_TX, USB_EDGE, USB_DEC = 0, 1, 2
    USB_TX_ORIGIN, USB_EDGE_ORIGIN, USB_DEC_ORIGIN = 0, 5, 22

    def usb_setup(self, usb_tx, usb_edge, usb_nrzi):
        """Load the three USB programs (firmware dicts) and start the receiver."""
        self.load(self.USB_TX, usb_tx, self.USB_TX_ORIGIN)
        self.load(self.USB_EDGE, usb_edge, self.USB_EDGE_ORIGIN)
        self.load(self.USB_DEC, usb_nrzi, self.USB_DEC_ORIGIN)
        self.enable((1 << self.USB_EDGE) | (1 << self.USB_DEC))

    # The packet identifiers (PIDs), which say what a packet is: tokens, data and handshakes.
    USB_OUT, USB_IN, USB_SETUP = 0x1, 0x9, 0xD
    USB_DATA0, USB_DATA1 = 0x3, 0xB
    USB_ACK, USB_NAK, USB_STALL = 0x2, 0xA, 0xE
    USB_TOKENS, USB_DATA = (USB_OUT, USB_IN, USB_SETUP), (USB_DATA0, USB_DATA1)
    USB_HANDSHAKES = (USB_ACK, USB_NAK, USB_STALL)

    @staticmethod
    def usb_crc16(data):
        """The CRC-16 of USB: x^16 + x^15 + x^2 + 1, the lowest bit first, starting from all ones,
        and inverted at the end. For b"123456789" it's 0xB4C8."""
        crc = 0xFFFF
        for byte in data:
            for i in range(8):
                crc = ((crc >> 1) ^ 0xA001) if (crc & 1) != ((byte >> i) & 1) else crc >> 1
        return crc ^ 0xFFFF

    @staticmethod
    def usb_crc5(value, nbits=11):
        """The CRC-5 of USB over the low `nbits` bits of `value`: x^5 + x^2 + 1, the lowest bit
        first, starting from all ones, and inverted at the end. For the 72 bits of b"123456789" it's
        0x19. The 11 bits of a token are the address and then the endpoint."""
        crc = 0x1F
        for i in range(nbits):
            crc = ((crc >> 1) ^ 0x14) if (crc ^ (value >> i)) & 1 else crc >> 1
        return crc ^ 0x1F

    @staticmethod
    def usb_words(pid, body=()):
        """The FIFO words that send one packet: SYNC, the byte with the PID and the bytes of `body`,
        each with its lowest bit first. After six ones comes an extra 0 (bit stuffing), a 0 changes
        the line and a 1 leaves it (NRZI), and each bit is one two-bit code, 1 for J and 3 for K. At
        the end come the end of the packet (0) and a code that lets go of the lines (2).

        The transmitter takes the whole packet from its FIFO, which has four words, so 64 codes.
        That limits a packet to 62 bits on the wire, with SYNC and the stuffed bits. Handshakes (16
        bits) and tokens (32 bits and at most 2 stuffed ones) always fit. A data packet has 32 bits
        besides its payload, so 3 bytes of payload fit (at most 6 stuffed bits) and 4 don't.
        `usb_queue` refuses what doesn't fit.
        """
        if not 0 <= pid < 16:
            raise ValueError("a USB PID has four bits")
        stuffed, ones = [], 0
        for byte in [0x80, ((~pid & 0xF) << 4) | pid] + list(body):
            for i in range(8):
                b = (byte >> i) & 1
                stuffed.append(b)
                ones = ones + 1 if b else 0
                if ones == 6:
                    stuffed.append(0)
                    ones = 0
        codes, level = [], 1
        for b in stuffed:
            if not b:
                level = 4 - level
            codes.append(level)
        codes += [0, 2]
        codes += [2] * ((16 - len(codes) % 16) % 16)
        return [sum(c << (2 * i) for i, c in enumerate(codes[j:j + 16])) for j in range(0, len(codes), 16)]

    @staticmethod
    def usb_data_words(pid, payload):
        """The FIFO words of a DATA0 or DATA1 packet: the payload and its CRC16, low byte first."""
        if pid not in Corollary.USB_DATA:
            raise ValueError("a data packet is DATA0 or DATA1")
        crc = Corollary.usb_crc16(payload)
        return Corollary.usb_words(pid, list(payload) + [crc & 0xFF, crc >> 8])

    @staticmethod
    def usb_token_words(pid, addr, endp):
        """The FIFO words of a SETUP, IN or OUT token: 7 bits of address, 4 of endpoint, CRC5."""
        if pid not in Corollary.USB_TOKENS or not 0 <= addr < 128 or not 0 <= endp < 16:
            raise ValueError("a token is SETUP, IN or OUT with a 7-bit address and a 4-bit endpoint")
        field = addr | (endp << 7)
        field |= Corollary.usb_crc5(field) << 11
        return Corollary.usb_words(pid, [field & 0xFF, field >> 8])

    @staticmethod
    def usb_handshake_words(pid):
        """The FIFO words of an ACK, NAK or STALL handshake, which is only a PID."""
        if pid not in Corollary.USB_HANDSHAKES:
            raise ValueError("a handshake is ACK, NAK or STALL")
        return Corollary.usb_words(pid)

    @staticmethod
    def usb_decode(data):
        """Take a received packet apart, given as its bytes from SYNC on: (pid, payload, crc_ok), or
        None if it isn't a well-formed packet. The payload of a token is [address, endpoint], and
        its check is the CRC5. A handshake has no payload and nothing to check. Anything else counts
        as data with a CRC16."""
        if len(data) < 2 or data[0] != 0x80 or (data[1] >> 4) != (~data[1] & 0xF):
            return None
        pid = data[1] & 0xF
        if pid in Corollary.USB_HANDSHAKES:
            return (pid, [], True) if len(data) == 2 else None
        if pid in Corollary.USB_TOKENS:
            if len(data) != 4:
                return None
            field = data[2] | (data[3] << 8)
            return pid, [field & 0x7F, (field >> 7) & 0xF], Corollary.usb_crc5(field) == field >> 11
        if len(data) < 4:
            return None
        payload, crc = data[2:-2], data[-2] | (data[-1] << 8)
        return pid, payload, crc == Corollary.usb_crc16(payload)

    def usb_queue(self, words):
        """Put a whole packet (the words from one of the functions above) into the FIFO of the
        stopped transmitter, then start it."""
        if len(words) > 4:
            raise ValueError("packet does not fit the four word FIFO (62 bits on the wire)")
        self.write(self.CTRL, self._enabled & ~(1 << self.USB_TX))
        for w in words:
            self.write(self.TXF + self.USB_TX, w)
        self.exec(self.USB_TX, self.USB_TX_ORIGIN + 4)     # jmp start
        self.enable(self._enabled | (1 << self.USB_TX))

    def usb_send(self, pid, payload):
        """Send a DATA0 or DATA1 packet with up to 3 bytes."""
        self.usb_queue(self.usb_data_words(pid, payload))

    def usb_token(self, pid, addr, endp):
        """Send a SETUP, IN or OUT token."""
        self.usb_queue(self.usb_token_words(pid, addr, endp))

    def usb_handshake(self, pid):
        """Send an ACK, NAK or STALL handshake."""
        self.usb_queue(self.usb_handshake_words(pid))

    def usb_receive(self):
        """Wait for the end of a packet and return it as `usb_decode` does: (pid, payload, crc_ok),
        or None if it isn't well-formed. The receiver is ready for the next packet afterwards."""
        start = _now_ms()
        while not (self.read(self.IRQ) >> 2) & 1:
            self._check_wait(start, "USB packet")
        base = self.SM_BASE + 8 * self.USB_DEC
        k = (self.read(base + self.ADDR) >> 8) & 0x3F       # bits left in the decoder's ISR
        self.exec(self.USB_DEC, 0x8000)                      # push
        n = (self.read(self.FLEVEL) >> (8 * self.USB_DEC + 4)) & 0xF
        words = [self.read(self.RXF + self.USB_DEC) for _ in range(n)]
        bits = [(w >> i) & 1 for w in words[:-1] for i in range(32)]
        bits += [(words[-1] >> (32 - k + i)) & 1 for i in range(k)] if words else []
        data = [sum(bits[8 * j + i] << i for i in range(8)) for j in range(len(bits) // 8)]
        self.write(self.IRQ, 0x0D)                           # clear end and start flags
        self.exec(self.USB_DEC, 0xE020)                      # set x, 0
        self.exec(self.USB_DEC, self.USB_DEC_ORIGIN)         # jmp set_y
        return self.usb_decode(data)
