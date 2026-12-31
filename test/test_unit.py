"""Test the host driver and harness without a simulator.

    python -m unittest test_unit

They check what the driver would write to the chip, what it refuses to load, and that it reads and
compares everything it has written. host/fake has the stand-in for the board and the chip.
"""

import json
import subprocess
import sys
import unittest
from unittest.mock import patch

import test as harness

sys.path.insert(0, str(harness.ROOT / "host"))
sys.path.insert(0, str(harness.ROOT / "host" / "fake"))
from fake_board import Board
from corollary_host import Corollary


class Recorder(Corollary):
    """The driver, but it writes down what it would send."""

    def __init__(self):
        self.writes = []
        super().__init__(None, timeout_ms=1)

    def _apply(self):
        pass

    def write(self, addr, value):
        self.writes.append((addr, value))

    def read(self, addr):
        return dict(self.writes).get(addr, 0)


def firmware(name):
    """The firmware image with this name."""
    return Corollary.firmware(harness.FIRMWARE / (name + ".json"))


def shifted(fw, delta, groups=("out", "set_", "side", "in_", "jmp")):
    """`fw` with these groups of pins moved up by `delta`. They have to be all the groups that it
    uses."""
    pc, ec = fw["config"]["pinctrl"], fw["config"]["execctrl"]
    base = {"out": pc & 31, "set_": (pc >> 5) & 31, "side": (pc >> 10) & 31, "in_": (pc >> 15) & 31,
            "jmp": (ec >> 10) & 31}
    return Corollary.retarget(fw, **{g: base[g] + delta for g in groups})


def moved(fw, origin):
    """`fw` as Lean writes `Firmware.at`: built for the address `origin`, and saying so."""
    new = json.loads(json.dumps(fw))
    new["words"] = [(w & ~31) | ((w + origin) & 31) if w >> 13 == 0 else w for w in fw["words"]]
    new["wrap"] = [(a + origin) % 32 for a in fw["wrap"]]
    new["entry"] = (fw["entry"] + origin) % 32
    new["origin"] = origin
    return new


def usb_line(words):
    """The line that these words for the USB transmitter make, one letter for each bit time (J, K,
    or 0 for SE0), up to where it lets go of the bus."""
    codes = [(w >> (2 * i)) & 3 for w in words for i in range(16)]
    release = codes.index(2)
    assert all(c == 2 for c in codes[release:]), "codes after the release"
    return "".join("0J-K"[c] for c in codes[:release])


def usb_bytes(line):
    """The bytes that a receiver takes from such a line. It starts at J, reads a change as 0 and no
    change as 1, and leaves out the stuffed bits. The first bit is the lowest. The line has to end
    with one SE0."""
    assert line.endswith("0") and "0" not in line[:-1], line
    bits, level, ones = [], "J", 0
    for state in line[:-1]:
        bit = int(state == level)
        level = state
        if ones == 6:
            assert bit == 0, "seven ones on the wire"
            ones = 0
            continue
        ones = ones + 1 if bit else 0
        bits.append(bit)
    assert len(bits) % 8 == 0, "not a whole number of bytes"
    return [sum(bits[i + j] << j for j in range(8)) for i in range(0, len(bits), 8)]


class DriverTests(unittest.TestCase):
    """What the driver writes to the registers."""
    def test_i2c_initialization(self):
        """The I2C program needs two SET pins while its lines are set up, and one afterwards."""
        d = Recorder()
        d.load(1, firmware("i2c"))
        pinctrl = [v for a, v in d.writes if a == 0x2D]
        self.assertEqual([(v >> 26) & 7 for v in pinctrl], [2, 1])

    def test_retarget_masks_wait_and_init(self):
        """`retarget` also moves the inversion masks, the setup and the pin inside a `wait gpio`,
        and it refuses pins that don't fit together."""
        original = firmware("i2c")
        sda, scl = original["pins"]["sda"], original["pins"]["scl"]
        low = min(sda, scl)
        moved_down = shifted(original, -low)
        self.assertEqual(moved_down["oe_inv"], original["oe_inv"] >> low)
        self.assertEqual(moved_down["pins"], {"sda": sda - low, "scl": scl - low})
        self.assertEqual((moved_down["init_pinctrl"] >> 5) & 31, ((original["init_pinctrl"] >> 5) & 31) - low)
        self.assertEqual(original["oe_inv"], (1 << sda) | (1 << scl))
        target = firmware("spi_target")
        cs = target["pins"]["cs_n"]
        self.assertEqual(target["words"][0] & 31, cs)                # wait 0 gpio cs_n
        low = min(target["pins"].values())
        self.assertEqual(shifted(target, -low, ("out", "set_", "in_", "jmp"))["words"][0] & 31, cs - low)
        with self.assertRaises(ValueError):
            Corollary.retarget(original, out=0, set_=1)
        with self.assertRaises(ValueError):
            Corollary.retarget(original, pin_map={sda: 0, scl: 2})

    def test_restore_settings_and_image_snapshot(self):
        """`restore` writes everything again as it was loaded, even if the caller has changed the
        dictionary."""
        d = Recorder()
        fw = firmware("crc_stream")
        d.load(0, fw)
        first = fw["words"][0]
        fw["words"][0] ^= 1
        d.set_clkdiv(0, 17)
        d.crc_setup(0, 0xA001, 0xFFFF)
        d.enable(1)
        d.writes.clear()
        d.restore()
        regs = dict(d.writes)
        self.assertEqual((regs[0x20], regs[0x26], regs[0x27]), (17, 0xA001, 0xFFFF))
        self.assertEqual(regs[0x40], first)
        self.assertEqual(d.writes[-1], (0, 1))
        d = Recorder()
        d.load(0, firmware("uart_tx"))
        d.set_gpio_inv(d.GPIO_OUTINV, 1)
        for _ in range(2):
            d.writes.clear()
            d.restore()
            self.assertEqual(d.read(d.GPIO_OUTINV), 1)
            self.assertEqual(d._gpio_inv[d.GPIO_OUTINV], 1)

    def test_load_bounds_and_inversion_composition(self):
        """Two programs can't overlap or want a shared pin inverted in two ways. Inversions of other
        pins are kept."""
        d = Recorder()
        with self.assertRaises(ValueError):
            d.load(3, firmware("uart_tx"))
        with self.assertRaises(ValueError):
            d.load(0, firmware("i2c"), 20)
        plain = firmware("uart_tx")
        pin = plain["pins"]["tx"]
        other = pin + 2 if pin < 6 else pin - 2
        fw = dict(plain, out_inv=1 << pin)
        d.load(0, fw)
        d.load(1, shifted_tx(fw, other), 4)
        self.assertEqual(d._gpio_inv[d.GPIO_OUTINV], (1 << pin) | (1 << other))
        with self.assertRaises(ValueError):
            d.load(2, plain, 8)  # the same pin, but not inverted
        d.load(0, plain)
        self.assertEqual(d._gpio_inv[d.GPIO_OUTINV], 1 << other)
        with self.assertRaises(ValueError):
            d.load(2, plain, 1)

    def test_polling_is_bounded(self):
        """Waiting ends with a timeout."""
        for method, ready in (("put", "tx_full"), ("get", "rx_empty")):
            d = Recorder()
            with patch.object(d, ready, return_value=True), \
                    patch("corollary_host._elapsed_ms", return_value=1):
                with self.assertRaisesRegex(OSError, "timeout"):
                    getattr(d, method)(0, 1) if method == "put" else d.get(0)
        d = Recorder()
        with patch("corollary_host._elapsed_ms", return_value=1):
            with self.assertRaisesRegex(OSError, "timeout"):
                d.usb_receive()


def shifted_tx(fw, pin):
    """uart_tx on another pin. Its out, set and side-set groups are all the TX pin."""
    return Corollary.retarget(fw, out=pin, set_=pin, side=pin)


def shifted_rx(fw, pin):
    """uart_rx on another pin. Its in group and its jmp pin are both the RX pin."""
    return Corollary.retarget(fw, in_=pin, jmp=pin)


class PinTests(unittest.TestCase):
    """What a program wants from its pins, against what the pads can do."""

    def test_shipped_images_ask_nothing_impossible(self):
        """Every firmware file that we ship passes the check."""
        for path in sorted(harness.FIRMWARE.glob("*.json")):
            with self.subTest(image=path.stem):
                Corollary.check_pins(Corollary.firmware(path))

    def test_retarget_rejects_impossible_roles(self):
        """`retarget` refuses pins whose pads can't do it, and the message says which pin and why."""
        tx, rx = firmware("uart_tx"), firmware("uart_rx")
        i2c, usb = firmware("i2c"), firmware("usb_tx")
        cases = [
            # an output on a pad that is only an input
            (lambda: shifted_tx(tx, 15),
             r"GPIO 15 \(ui_in\[3\], input only\) cannot be an output \(side-set\)"),
            (lambda: shifted_rx(rx, 8),
             r"GPIO 8 \(uo_out\[1\], output only\) cannot be an input \(wait pin\)"),
            # I2C has to let go of its lines, so the driver of the pad has to be able to switch off
            (lambda: Corollary.retarget(i2c, pin_map={i2c["pins"]["sda"]: 8, i2c["pins"]["scl"]: 9}),
             r"GPIO 8 \(uo_out\[1\], output only\) cannot be switched between input and output \(out pindirs\)"),
            (lambda: Corollary.retarget(usb, pin_map={usb["pins"]["dp"]: 9, usb["pins"]["dm"]: 10}),
             r"GPIO 9 \(uo_out\[2\], output only\) cannot be released \(set pindirs\)"),
            (lambda: Corollary.retarget(dict(tx, out_inv=1 << tx["pins"]["tx"]), pin_map={tx["pins"]["tx"]: 16}),
             r"GPIO 16 \(ui_in\[4\], input only\) cannot be an output"),
            (lambda: Corollary.retarget(tx, pin_map={tx["pins"]["tx"]: 20}), "virtual GPIO 0..19"),
        ]
        for attempt, message in cases:
            with self.subTest(message=message):
                with self.assertRaisesRegex(ValueError, message):
                    attempt()

    def test_retarget_accepts_what_the_pads_can_do(self):
        """It accepts everything that works."""
        tx, rx = firmware("uart_tx"), firmware("uart_rx")
        # the board's serial port (docs/PROTOCOLS.md, "Pins"): TX on uo_out[4], RX on ui_in[3]
        self.assertEqual(shifted_tx(tx, 11)["pins"], {"tx": 11})
        self.assertEqual(shifted_rx(rx, 15)["pins"], {"rx": 15})
        # reading the chip's own output is only allowed if we ask for it
        fed = Corollary.retarget(rx, in_=8, jmp=8, feedback=True)
        self.assertTrue(fed["feedback"])
        Corollary.check_pins(fed)
        del fed["feedback"]
        with self.assertRaisesRegex(ValueError, "GPIO 8"):
            Corollary.check_pins(fed)

    def test_load_rejects_impossible_roles(self):
        """`load` makes the same check, instruction by instruction, before it writes anything."""
        def image(word, pinctrl, **more):
            return dict({"name": "t", "words": [word], "wrap": [0, 0], "config":
                         {"clkdiv": 1, "execctrl": 0, "shiftctrl": 0, "pinctrl": pinctrl}}, **more)

        in_pins_8, in_pins_7, out_pins_1, set_pindirs_1 = 0x4008, 0x4007, 0x6001, 0xE081
        bad = [
            (image(out_pins_1, (1 << 20) | 15), "GPIO 15 .* cannot be an output .out pins."),
            (image(out_pins_1, (2 << 20) | 14), "GPIO 15 .* cannot be an output .out pins."),
            (image(set_pindirs_1, (1 << 26) | (17 << 5)), "GPIO 17 .* cannot be an output .set pindirs."),
            (image(in_pins_7, 8 << 15), "GPIO 8 .* cannot be an input .in pins."),
            (image(in_pins_8, 20 << 15), r"GPIO 20 \(not connected\) cannot be an input"),
            (image(0x2089, 0), "GPIO 9 .* cannot be an input .wait gpio."),
            (image(0x00C0, 0, config={"clkdiv": 1, "execctrl": 12 << 10, "shiftctrl": 0, "pinctrl": 0}),
             "GPIO 12 .* cannot be an input .jmp pin."),
            (image(0xA042, 0, oe_inv=1 << 9), r"GPIO 9 \(uo_out\[2\], output only\) has no bit in oe_inv"),
            (image(0xA042, 0, out_inv=1 << 15), "GPIO 15 .* has no bit in out_inv"),
            (image(0xA042, 0, init=[out_pins_1], init_pinctrl=(1 << 20) | 19), "GPIO 19 .* cannot be an output"),
        ]
        for fw, message in bad:
            with self.subTest(message=message):
                d = Recorder()
                with self.assertRaisesRegex(ValueError, message):
                    d.load(0, fw)
                self.assertEqual(d.writes, [], "a rejected image must not reach the chip")
        good = [
            image(in_pins_8, 15 << 15),                    # GPIO 15..19 and three that read zero
            image(0x4000, 0),                              # in pins, 32: reads all pins at once
            image(in_pins_7, 8 << 15, feedback=True),      # its own outputs, and it says so
            image(set_pindirs_1, (1 << 26) | (11 << 5)),   # drives a pad that is always driven
            image(0xE080, (1 << 26) | (16 << 5)),          # lets go of a pad that is never driven
            image(0xA0C0, (5 << 20) | 15),                 # mov isr, pins: we don't look at these
        ]
        for fw in good:
            Recorder().load(0, fw)


class RelocationTests(unittest.TestCase):
    """The fields "origin" and "relocatable" of a firmware image: where it was built to run, and
    whether it can be moved."""

    def test_image_is_stored_for_its_origin(self):
        """An image for address 4 loads there, and moves to any other address as well as the one for
        address 0."""
        base = firmware("uart_rx")                         # has jumps, a wrap and an entry
        at4 = moved(base, 4)
        self.assertNotEqual(at4["words"], base["words"])
        loads = {}
        for label, fw, origin in (("home", at4, None), ("back", at4, 0), ("plain", base, None),
                                  ("up", base, 4), ("explicit", at4, 4)):
            d = Recorder()
            d.load(0, fw, origin)
            loads[label] = d.writes
        self.assertEqual(loads["back"], loads["plain"])
        self.assertEqual(loads["home"], loads["up"])
        self.assertEqual(loads["home"], loads["explicit"])
        self.assertEqual([v for a, v in loads["home"] if 0x44 <= a < 0x60], at4["words"])
        self.assertEqual(dict(loads["home"])[0x23], at4["entry"])

    def test_fixed_origin_image_is_not_moved(self):
        """An image that can't be moved is refused anywhere else, before anything is written."""
        usb = firmware("usb_tx")                           # `out pc, 2`: targets come from data
        self.assertTrue(any(w >> 13 == 3 and (w >> 5) & 7 == 5 for w in usb["words"]))
        fixed = dict(usb, origin=0, relocatable=False)
        d = Recorder()
        with self.assertRaisesRegex(ValueError, "usb_tx is not relocatable: it runs only at origin 0, not 8"):
            d.load(0, fixed, 8)
        self.assertEqual(d.writes, [])
        d.load(0, fixed)
        d.load(0, fixed, 0)
        self.assertEqual([v for a, v in d.writes if 0x40 <= a < 0x60], usb["words"] * 2)
        elsewhere = dict(moved(usb, 5), relocatable=False)
        d = Recorder()
        with self.assertRaisesRegex(ValueError, "only at origin 5, not 0"):
            d.load(0, elsewhere, 0)
        d.load(0, elsewhere)
        self.assertEqual(d.writes[0][0], 0x45)
        # without "relocatable" an image can be moved, and without "origin" it's for address 0
        legacy = {k: v for k, v in usb.items() if k not in ("origin", "relocatable")}
        Recorder().load(0, legacy, 8)

    def test_usb_setup_keeps_the_transmitter_at_its_origin(self):
        """`usb_setup` puts the three programs at the addresses they are made for."""
        d = Recorder()
        d.usb_setup(dict(firmware("usb_tx"), relocatable=False), firmware("usb_edge"), firmware("usb_nrzi"))
        self.assertEqual([origin for _, _, origin in d._loads], [0, 5, 22])


class UsbTests(unittest.TestCase):
    """The functions that make USB packets and read them."""

    def test_published_check_values(self):
        """The checksums agree with published values."""
        self.assertEqual(Corollary.usb_crc16(b"123456789"), 0xB4C8)  # CRC-16/USB in the CRC catalogue
        self.assertEqual(Corollary.usb_crc5(int.from_bytes(b"123456789", "little"), 72), 0x19)  # CRC-5/USB
        # from "Cyclic Redundancy Checks in USB" by the USB-IF: address, endpoint, and the CRC5 in the
        # order in which it's sent
        for addr, endp, wire in ((0x15, 0xE, "10111"), (0x3A, 0xA, "11100"), (0x70, 0x4, "01110")):
            crc = Corollary.usb_crc5(addr | (endp << 7))
            self.assertEqual("".join(str((crc >> i) & 1) for i in range(5)), wire)

    def test_hand_checked_packets(self):
        """Three short packets, worked out by hand."""
        # SYNC is KJKJKJKK. After it a 0 changes the line and a 1 doesn't.
        ack = Corollary.usb_handshake_words(Corollary.USB_ACK)
        self.assertEqual(usb_line(ack), "KJKJKJKK" "JJKJJKKK" "0")           # PID 0xD2
        setup = Corollary.usb_token_words(Corollary.USB_SETUP, 0, 0)
        self.assertEqual(usb_line(setup), "KJKJKJKK" "KJJJKKJK" "JKJKJKJK" "JKJKKJKJ" "0")  # 2D 00 10
        empty = Corollary.usb_data_words(Corollary.USB_DATA1, [])
        self.assertEqual(usb_line(empty), "KJKJKJKK" "KKJJKJJK" "JKJKJKJK" "JKJKJKJK" "0")  # 4B 00 00
        self.assertEqual((len(ack), len(setup), len(empty)), (2, 3, 3))

    def test_packets_as_a_receiver_reads_them(self):
        """Decoding the line gives the packet back, for packets that every USB host sends."""
        token, data, shake = Corollary.usb_token_words, Corollary.usb_data_words, Corollary.usb_handshake_words
        packets = [
            (token(Corollary.USB_SETUP, 0, 0), [0x80, 0x2D, 0x00, 0x10]),
            (token(Corollary.USB_IN, 0, 0), [0x80, 0x69, 0x00, 0x10]),
            (token(Corollary.USB_OUT, 0, 0), [0x80, 0xE1, 0x00, 0x10]),
            (token(Corollary.USB_SETUP, 1, 0), [0x80, 0x2D, 0x01, 0xE8]),
            (token(Corollary.USB_OUT, 0x3A, 0xA), [0x80, 0xE1, 0x3A, 0x3D]),
            (shake(Corollary.USB_ACK), [0x80, 0xD2]),
            (shake(Corollary.USB_NAK), [0x80, 0x5A]),
            (shake(Corollary.USB_STALL), [0x80, 0x1E]),
            # GET_DESCRIPTOR(device), the first data a host sends to a new device: CRC16 0x94DD
            (data(Corollary.USB_DATA0, [0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x40, 0x00]),
             [0x80, 0xC3, 0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x40, 0x00, 0xDD, 0x94]),
            (data(Corollary.USB_DATA1, []), [0x80, 0x4B, 0x00, 0x00]),
        ]
        for words, expected in packets:
            with self.subTest(packet=bytes(expected).hex()):
                self.assertEqual(usb_bytes(usb_line(words)), expected)
        # SET_ADDRESS(1), which comes next: CRC16 0x25EB
        self.assertEqual(Corollary.usb_crc16([0x00, 0x05, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]), 0x25EB)

    def test_every_token_and_handshake_fits(self):
        """All tokens and handshakes fit into the FIFO."""
        longest = 0
        for pid in Corollary.USB_TOKENS:
            for addr in range(128):
                for endp in range(16):
                    words = Corollary.usb_token_words(pid, addr, endp)
                    line = usb_line(words)
                    field = addr | (endp << 7) | (Corollary.usb_crc5(addr | (endp << 7)) << 11)
                    self.assertEqual(usb_bytes(line), [0x80, ((~pid & 15) << 4) | pid, field & 255, field >> 8])
                    self.assertEqual(Corollary.usb_decode(usb_bytes(line)), (pid, [addr, endp], True))
                    longest = max(longest, len(line) - 1)
        self.assertEqual(longest, 34)                # 32 bits and at most 2 stuffed ones
        for pid in Corollary.USB_HANDSHAKES:
            self.assertEqual(len(usb_line(Corollary.usb_handshake_words(pid))) - 1, 16)

    def test_the_62_bit_limit(self):
        """Three bytes of data always fit, with the most stuffed bits there can be, and four are
        refused."""
        # 7 stuffed bits would take 42 ones in a row, so the data FF FF FF with the CRC FFFF
        self.assertNotEqual(Corollary.usb_crc16([0xFF] * 3), 0xFFFF)
        worst = 0
        for pid in Corollary.USB_DATA:
            for a in (0x00, 0xFF, 0x7F, 0xFE, 0x3F, 0xFC, 0xBF, 0xFD, 0x7E):
                for b in (0x00, 0xFF, 0x7F, 0xFE, 0xF7, 0xEF):
                    for c in range(256):
                        words = Corollary.usb_data_words(pid, [a, b, c])
                        worst = max(worst, len(usb_line(words)) - 1)
                        self.assertLessEqual(len(words), 4)
        self.assertEqual(worst, 62)
        d = Recorder()
        for payload in ([0] * 4, [0xFF] * 4, [1, 2, 3, 4, 5, 6, 7, 8]):
            with self.assertRaisesRegex(ValueError, "62 bits"):
                d.usb_send(Corollary.USB_DATA0, payload)
        self.assertEqual(d.writes, [])
        for call in (lambda: Corollary.usb_token_words(Corollary.USB_ACK, 0, 0), lambda: Corollary.usb_token_words(Corollary.USB_IN, 128, 0),
                     lambda: Corollary.usb_token_words(Corollary.USB_IN, 0, 16), lambda: Corollary.usb_handshake_words(Corollary.USB_IN),
                     lambda: Corollary.usb_data_words(Corollary.USB_SETUP, []), lambda: Corollary.usb_words(16)):
            with self.assertRaises(ValueError):
                call()

    def test_decode(self):
        """`usb_decode` on good packets, on one with a wrong CRC, and on packets that aren't
        well-formed."""
        self.assertEqual(Corollary.usb_decode([0x80, 0xD2]), (Corollary.USB_ACK, [], True))
        self.assertEqual(Corollary.usb_decode([0x80, 0x2D, 0x01, 0xE8]), (Corollary.USB_SETUP, [1, 0], True))
        self.assertEqual(Corollary.usb_decode([0x80, 0x2D, 0x01, 0xE0]), (Corollary.USB_SETUP, [1, 0], False))
        self.assertEqual(Corollary.usb_decode([0x80, 0xC3, 0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x40, 0x00, 0xDD, 0x94]),
                         (Corollary.USB_DATA0, [0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x40, 0x00], True))
        self.assertEqual(Corollary.usb_decode([0x80, 0xC3, 0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x40, 0x01, 0xDD, 0x94])[2], False)
        for malformed in ([], [0x80], [0x81, 0xD2], [0x80, 0xD3], [0x80, 0xD2, 0x00], [0x80, 0x2D, 0x01],
                          [0x80, 0xC3, 0x00]):
            self.assertIsNone(Corollary.usb_decode(malformed))

    def test_send_and_receive_through_the_port(self):
        """The same through the driver, with the stand-in chip."""
        board = Board()
        chip, d = board.chip, Corollary(board)
        d.usb_setup(firmware("usb_tx"), firmware("usb_edge"), firmware("usb_nrzi"))
        d.usb_token(Corollary.USB_SETUP, 3, 0)
        self.assertEqual(chip.tx[0], Corollary.usb_token_words(Corollary.USB_SETUP, 3, 0))
        self.assertEqual((chip.pc[0], chip.enable), (4, 0b111))
        for packet in ([0x80, 0xD2], [0x80, 0x2D, 0x01, 0xE8], [0x80, 0x4B, 0x00, 0x00],
                       [0x80, 0xC3, 0x80, 0x06, 0x00, 0x01, 0x00, 0x00, 0x40, 0x00, 0xDD, 0x94]):
            # as the decoder on the chip leaves it: whole words in the RX FIFO, and the rest at the
            # top of its ISR
            bits = [(byte >> i) & 1 for byte in packet for i in range(8)]
            whole, rest = len(bits) // 32, len(bits) % 32
            chip.rx[2] = [sum(b << i for i, b in enumerate(bits[32 * j:32 * j + 32])) for j in range(whole)]
            chip.isr[2] = sum(b << (32 - rest + i) for i, b in enumerate(bits[32 * whole:]))
            chip.isr_count[2], chip.irq = rest, 1 << 2
            self.assertEqual(d.usb_receive(), Corollary.usb_decode(packet))
            self.assertEqual(chip.irq, 0)


class PortTests(unittest.TestCase):
    """The SPI port and reading back, with the stand-in chip of host/fake."""

    def test_port_writes_leave_input_pins_alone(self):
        """The driver keeps the levels of ui_in[3..7] and makes them inputs of the microcontroller."""
        board = Board(ui_in=0xA8)
        d = Corollary(board)
        modes = [getattr(board.pins, "ui_in%d" % i).mode for i in range(8)]
        self.assertEqual(modes, [board.pins.OUT] * 3 + [board.pins.IN] * 5)
        self.assertEqual(board.ui_in.value, 0xA8 | 0b100)
        board.waveform = []
        d.write(0x25, 0xDEADBEEF)
        self.assertEqual({v & 0xF8 for v in board.waveform}, {0xA8})
        self.assertEqual(board.chip.cfg[0][5], 0xDEADBEEF)

    def test_transaction_waveform_and_cost(self):
        """The levels of one transaction, edge by edge, and how many port accesses it takes."""
        board = Board()
        d = Corollary(board)
        board.waveform = []
        counts = (board.ui_in.writes, board.ui_in.reads, board.uo_out.reads)
        self.assertEqual(d.read(Corollary.ID), Corollary.ID_VALUE)
        self.assertEqual((board.ui_in.writes - counts[0], board.ui_in.reads - counts[1],
                          board.uo_out.reads - counts[2]), (83, 1, 32))
        d.write(Corollary.IRQ, 0)
        self.assertEqual((board.ui_in.writes - counts[0], board.ui_in.reads - counts[1],
                          board.uo_out.reads - counts[2]), (166, 2, 32))        # a write doesn't read MISO
        del board.waveform[83:]
        wave = board.waveform
        self.assertEqual((wave[0], wave[-2], wave[-1]), (0, 0, 0b100))     # CS_n low ... SCK low, CS_n high
        self.assertTrue(all(not v & 0b100 for v in wave[:-1]))
        edges = wave[1:-2]
        self.assertEqual([v & 1 for v in edges], [0, 1] * 40)              # mode 0: SCK idles low
        self.assertTrue(all(a >> 1 == b >> 1 for a, b in zip(edges[::2], edges[1::2])), "MOSI moved while SCK was high")
        sent = int("".join(str((v >> 1) & 1) for v in edges[1::2]), 2)
        self.assertEqual(sent, Corollary.ID << 32)                         # read, address, zeros
        for addr, value in ((0x21, 0x1ABCDE), (0x26, 0xFFFFFFFF), (0x26, 0x80000001), (0x40, 0x1234)):
            d.write(addr, value)
        self.assertEqual((d.read(0x21), d.read(0x26), board.chip.imem[0]), (0x1ABCDE, 0x80000001, 0x1234))

    def test_verify(self):
        """`verify` finds every kind of difference and says what it is, and it only reads through a
        machine that is stopped."""
        board = Board()
        chip, d = board.chip, Corollary(board)
        tx, rx = firmware("uart_tx"), firmware("uart_rx")
        d.load(0, tx, 3)
        d.load(1, rx, 12)
        d.set_clkdiv(1, 27)
        d.enable(0b001)
        chip.pc[1] = 17                                    # verify reads through machine 1 ...
        words = len(tx["words"]) + len(rx["words"])
        self.assertEqual(d.verify(), words + 2 * 5 + 3 + 1)
        self.assertEqual(chip.pc[1], 17)                   # ... and puts its program counter back
        self.assertEqual(d.read_program(2, 3, len(tx["words"])), tx["words"][:3] + [tx["words"][3] + 3])
        self.assertEqual(d.verify(via=2), words + 14)
        # one change of each kind
        for change, undo, message in (
                (lambda: chip.imem.__setitem__(14, chip.imem[14] ^ 0x8000), None, "program word 14: wrote 0x4001, read 0xc001"),
                (lambda: chip.cfg[1].__setitem__(0, 1), None, "register 0x28: wrote 0x1b, read 0x1"),
                (lambda: chip.cfg[0].__setitem__(5, 0), None, "register 0x25: wrote 0x"),
                (lambda: chip.inv.__setitem__(0x0A, 1 << 14), None, "out_inv: wrote 0x0, read 0x4000"),
                (lambda: setattr(chip, "enable", 0b011), None, "enable mask: wrote 0x1, read 0x3")):
            saved = (list(chip.imem), [list(c) for c in chip.cfg], dict(chip.inv), chip.enable)
            change()
            with self.subTest(message=message):
                with self.assertRaisesRegex(OSError, "readback differs in 1 of 27 values, first " + message):
                    d.verify(via=2)
            chip.imem, chip.cfg, chip.inv, chip.enable = saved
        self.assertEqual(d.verify(), 27)
        # the machine that we read through has to be stopped
        with self.assertRaisesRegex(ValueError, "disabled machine"):
            d.verify(via=0)
        chip.stalled[1] = 1
        with self.assertRaisesRegex(ValueError, "machine 1 is stalled"):
            d.read_program(1, 0)
        self.assertEqual(d.verify(), 27)                   # reads through machine 2
        self.assertEqual(chip.pc[1], 17)
        chip.stalled[2] = 1
        with self.assertRaisesRegex(ValueError, "disabled and not stalled"):
            d.verify()
        chip.stalled[1] = chip.stalled[2] = 0
        d.load(2, firmware("crc_stream"), 31)
        d.enable(0b111)
        with self.assertRaisesRegex(ValueError, "disabled and not stalled"):
            d.verify()
        # the chip forgets everything, and restore() brings back exactly what verify() checks
        d.enable(0b001)
        board.reset_project(True)
        with self.assertRaisesRegex(OSError, "readback differs in"):
            d.verify()
        d.restore()
        self.assertEqual(d.verify(), 27 + 1 + 5)

    def test_smoke_script(self):
        """host/smoke.py, which CI runs under MicroPython, passes here too."""
        run = subprocess.run([sys.executable, str(harness.ROOT / "host" / "smoke.py")],
                             capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("smoke run passed", run.stdout)


class TraceTests(unittest.TestCase):
    """The harness refuses scenarios that make no sense."""
    def test_truncated_transactions_rejected(self):
        """A transaction that isn't over when the scenario ends."""
        for op, cycle in (("write", 650), ("read", 390)):
            sc = {"cycles": 400, "host": [{"op": op, "cycle": cycle, "addr": 0}]}
            golden = {"rows": [[i] for i in range(400)], "reads": []}
            with self.assertRaisesRegex(AssertionError, "unfinished"):
                harness.validate_scenario(sc, golden)

    def test_environment_ambiguity_rejected(self):
        """Levels that are out of order or given twice, and wires that end at an output or at the
        same pin."""
        with self.assertRaises(AssertionError):
            harness.Stimulus([(2, 0), (1, 1)])
        with self.assertRaises(AssertionError):
            harness.Stimulus([(1, 0), (1, 1)])
        with self.assertRaises(AssertionError):
            harness.Loopback([(0, 15), (1, 15)])
        with self.assertRaises(AssertionError):
            harness.Loopback([(0, 8)])

    def test_all_shipped_trace_contracts(self):
        """All scenarios in the repository are fine."""
        for path in harness.SCENARIOS.glob("*.trace.json"):
            sc = json.loads(path.with_name(path.name.replace(".trace", "")).read_text())
            golden = json.loads(path.read_text())
            with self.subTest(scenario=sc["name"]):
                harness.validate_scenario(sc, golden)
                harness.make_env(sc["env"])


if __name__ == "__main__":
    unittest.main()
