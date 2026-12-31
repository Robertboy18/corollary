"""Map proved drawings in ../sigrok to decoder inputs and expected results for decode.py.

The letters in a drawing are its payload bits. What the decoder has to read is computed from them,
the way the comment in the drawing or its line in ../sigrok/table.tsv explains them. Only the
wording around a number, for example "Tag: ", is the decoder's. A `=` in front asks for exactly this
text and a `~` for a regular expression. Otherwise the text has to appear as a whole word.
"""
import re

LETTERS = "abcdefghijklmnopqrstuvwxyz012345"


def number(letters, b):
    """The number with these letters as its bits, the highest first."""
    return int("".join(str(b[c]) for c in letters), 2)


def parity(letters, b):
    """1 if an odd number of these bits are 1."""
    return sum(b[c] for c in letters) & 1


class Case:
    """How one drawing is played to its decoder.

    * `wires`: which line of the drawing goes to which channel of the decoder.
    * `want(b)`: what the decoder has to say for the payload `b`, in this order, as pairs (class of
      the annotation, text).
    * `options`: options of the decoder.
    * `host(b, r)`: sets the bits that depend on others, which is the host's job, and leaves out
      values that the protocol doesn't have. `r` makes random numbers, and `b["drawing"]` has the
      cells of the first line, for codes in which a level depends on the one before.
    * `never`: classes that must not appear.
    * `released`: the level of a line that nobody drives.
    * `unknown`: how to fill the cells that the drawing leaves open, if not at random.
    * `times`: how often the drawing is played.
    * `before`, `after`, `between`: levels in front of it, behind it and in between, in cells.
    * `samples`: how many for each cell.
    * `rest`: cells at rest before and after.
    * `strict`: classes in which nothing may come first or in between.
    * `note`: a remark for the table.
    """

    def __init__(self, wires, want, options=(), host=None, never=(), released=(), unknown=(), times=1, before=None, after=None, between=(), samples=0, rest=20, strict=(), note=""):
        self.wires, self.want, self.options, self.host, self.never = wires, want, dict(options), host, never
        self.released, self.unknown, self.times, self.before, self.after = dict(released), dict(unknown), times, before, after
        self.between, self.samples, self.rest, self.strict, self.note = list(between), samples, rest, strict, note


CASES = {}

# ---------------------------------------------------------------- serial lines and buses
CASES["aud"] = Case(dict(audck="audck", naudsync="naudsync", audata0="audata0", audata1="audata1", audata2="audata2", audata3="audata3"),
                    lambda b: [("dest", "0x%08X" % number(LETTERS[::-1], b))])


def host(b, r):
    """The two parity bits."""
    b["e"], b["n"] = parity("abcd", b), parity("fghijklm", b)


CASES["avr_pdi"] = Case(
    dict(reset="pdi_clk", data="pdi_data"),
    lambda b: [("cmd-data", "STCS %s 0x%02x" % ({0: "status", 1: "reset", 2: "ctrl"}.get(number("dcba", b), "r%d" % number("dcba", b)), number("mlkjihgf", b)))],
    host=host, never=("parity-err", "stop-err"))


def host(b, r):
    """The four highest bits are zero, because the decoder only takes 16 bits as the number."""
    b.update(q=0, r=0, s=0, t=0)


def length(b):
    """The length that the caliper shows, in inches or millimeters."""
    x = (-1) ** b["u"] * number("tsrqponmlkjihgfedcba", b)
    return [("measurement", "%sin" % (x / 2000) if b["v"] else "%smm" % (x / 100))]


CASES["caliper"] = Case(dict(clk="clk", data="data"), length, host=host, never=("warning",),
                        note="the decoder takes 16 bits as the number and the drawing has 20, so the upper four are kept at zero (up to 655.35 mm)")
CASES["can"] = Case(dict(can_rx="can_tx"), lambda b: [("id", "128"), ("dlc", "0"), ("crc-sequence", "0x1c05"), ("eof", "End of frame")],
                    options=dict(nominal_bitrate=500000), never=("warning",))


def host(b, r):
    """An address between 0x08 and 0x77."""
    v = r.randrange(0x08, 0x78)
    b.update({c: v >> i & 1 for i, c in enumerate("abcdefg")})


CASES["i2c"] = Case(
    dict(scl="scl", sda="sda"),
    lambda b: [("start", "Start"), ("address-read", "%02X" % number("gfedcba", b)), ("nack" if b["p"] else "ack", "NACK" if b["p"] else "ACK"),
               ("data-read", "%02X" % number("onmlkjih", b)), ("nack", "NACK"), ("stop", "Stop")],
    options=dict(address_format="shifted"), host=host, never=("warning",),
    note="addresses 0x08 to 0x77; the others are reserved, and after 0x78 to 0x7b the decoder expects a second address byte")
CASES["i2s"] = Case(dict(sck="sck", ws="ws", sd="sd"), lambda b: [("left", "~Left channel: %06x.." % number("xwvutsrqponmlkjihgfedcba", b))], samples=4)
CASES["jtag"] = Case(dict(tck="tck", tms="tms", tdi="tdi", tdo="tdo"), lambda b: [("bitstring-tdo", "(0x%x), 32 bits" % number(LETTERS[::-1], b))])
CASES["lpc"] = Case(
    dict(lframe="lframe", lclk="lclk", lad0="lad0", lad1="lad1", lad2="lad2", lad3="lad3"),
    lambda b: [("start", "START"), ("cycle-type", "I/O read"), ("addr", "0x%04x" % number("ponmlkjihgfedcba", b)), ("sync", "Ready"), ("data", "0x%02x" % number("10zyxwvu", b))],
    host=lambda b, r: b.update(q=0, r=0, s=0, t=0), never=("warning",),
    note="not read: the decoder counts one clock too many for START when LFRAME# is low for one clock, whatever the timing of the lines")
CASES["mdio"] = Case(dict(mdc="mdc", mdio="mdio"),
                     lambda b: [("decode", "READ:  %04X PHYAD: %02d REGAD: %02d" % (number("ponmlkjihgfedcba", b), number("zyxwv", b), number("utsrq", b)))], never=("frame-error",))
CASES["onewire_link"] = Case(
    dict(owr="dq"), lambda b: [("reset", "Reset"), ("presence", "Presence: false" if b["a"] else "Presence: true")], never=("warning",),
    unknown=dict(dq=lambda k, b: b["a"] if 36 <= k <= 46 else 1),
    note="the line of the device is only drawn where the chip looks; it got a pulse from 30 to 195 us after the release")
CASES["parallel"] = Case(dict(clk="clk", **{f"d{i}": f"d{i}" for i in range(8)}), lambda b: [("word", "%08x" % number(LETTERS[::-1], b))], options=dict(wordsize=4))
CASES["pjdl"] = Case(dict(data="data"), lambda b: [("frame_init", "=FRAME INIT"), ("byte", "%02X" % number("hgfedcba", b))], released=dict(data=0), never=("sync_loss",))
CASES["ps2"] = Case(dict(clk="clk", data="data"), lambda b: [("start-bit", "Start"), ("word", "%02x" % number("hgfedcba", b)), ("parity-ok", "Parity"), ("stop-bit", "Stop")],
                    host=lambda b, r: b.update(i=1 - parity("abcdefgh", b)), never=("parity-err",))
CASES["sdq"] = Case(dict(sdq="sdq"), lambda b: [("break", "Break"), ("byte", "=Byte: 0x%02x" % number("hgfedcba", b))])
CASES["sle44xx"] = Case(dict(rst="rst", clk="clk", io="io"),
                        lambda b: [("reset_sym", "Reset")] + [("atr_byte", "%02x" % number(x[::-1], b)) for x in ("abcdefgh", "ijklmnop", "qrstuvwx", "yz012345")])
CASES["spi"] = Case(
    dict(clk="sck", cs="cs", mosi="mosi", miso="miso"),
    lambda b: [("mosi-data", "%02X" % number("ponmlkji", b)), ("mosi-data", "%02X" % number("hgfedcba", b)),
               ("miso-data", "%02X" % number("543210zy", b)), ("miso-data", "%02X" % number("xwvutsrq", b))],
    options=dict(cpol=1, cpha=1), never=("warning",))
CASES["st7735"] = Case(dict(cs="cs", clk="clk", mosi="mosi", dc="dc"), lambda b: [("command", "%02X" % number("ponmlkji", b)), ("data", "%02X" % number("hgfedcba", b))])
CASES["tdm_audio"] = Case(dict(clock="clock", frame="frame", data="data"),
                          lambda b: [("ch0|ch1|ch2", "Channel 1: %04x" % number("543210zyxwvutsrq", b)), ("ch0|ch1|ch2", "Channel 2: %04x" % number("ponmlkjihgfedcba", b))],
                          options=dict(bps=16, channels=2))
CASES["tlc5620"] = Case(dict(clk="clk", data="data", load="load", ldac="ldac"),
                        lambda b: [("dac-select", "DAC" + "ABCD"[number("kj", b)]), ("gain", "x%d" % (1 + b["i"])), ("value", "%d" % number("hgfedcba", b)), ("data-latch", ""), ("ldac-fall", "")],
                        never=("invalid-cmd",))
CASES["uart"] = Case(dict(tx="tx"), lambda b: [("tx-start", "Start"), ("tx-data", "%02X" % number("hgfedcba", b)), ("tx-parity-ok", "Parity"), ("tx-stop", "Stop")],
                     options=dict(baudrate=19200, parity="even"), host=lambda b, r: b.update(i=parity("abcdefgh", b)), never=("tx-parity-err", "tx-warning"))


def host(b, r):
    """The letters are levels here: a zero changes the line and a one leaves it. K means that D+ is
    high, and SYNC ends with K."""
    b["value"], level = r.choice([0x5A, 0xD2, 0x1E]), 1
    for i, c in enumerate("abcdefgh"):
        level = level if b["value"] >> i & 1 else 1 - level
        b[c] = level


CASES["usb_signalling"] = Case(
    dict(dp="dp", dm="dm"), lambda b: [("sop", "SOP")] + [("bit", "=" + x) for x in "00000001" + "".join(str(b["value"] >> i & 1) for i in range(8))] + [("eop", "EOP")],
    options=dict(signalling="low-speed"), host=host, released=dict(dp=0, dm=1), never=("error", "stuffbit"), samples=4, rest=200, strict=("bit",),
    note="the three handshakes that the comment in the drawing names, ACK, NAK and STALL")


def host(b, r):
    """The CRC-24 over header and data, from FlexRay 2.1, for channel A."""
    s = b["drawing"]
    first, bits, crc = s.index("_____") + 6, [], 0xFEDCBA
    for byte in range(5):
        bits += [{"-": 1, "_": 0}[c] if c in "-_" else b[c] for c in s[first + 10 * byte + 2:first + 10 * byte + 10]]
    for x in bits:
        crc = (crc << 1 & 0xFFFFFF) ^ (0x5D6DCB if x ^ (crc >> 23 & 1) else 0)
    b.update({c: crc >> (23 - i) & 1 for i, c in enumerate("xwvutsrqponmlkjihgfedcba")})


CASES["flexray"] = Case(
    dict(channel="txd"),
    lambda b: [("id", "1"), ("length", "0"), ("header-crc", "0x1bc (OK)"), ("cycle", "%d" % number("3210zy", b)), ("frame-crc", "0x%x (OK)" % number("xwvutsrqponmlkjihgfedcba", b))],
    options=dict(bitrate=5000000), host=host, never=("warning",))


def host(b, r):
    """A data channel, and never ten equal bits in a row, because the decoder gives up on those."""
    while True:
        b.update({c: r.randrange(2) for c in "ihgfedcba"})
        channel = r.randrange(4, 12)
        b.update({c: channel >> i & 1 for i, c in enumerate("klmn")})
        bits = "000" + "".join(str(b[c]) for c in "nmlkjihgfedcba")
        if "0" * 10 not in bits and "1" * 10 not in bits:
            return


CASES["lfast"] = Case(
    dict(data="txp"),
    lambda b: [("sync", "Sync"), ("header_ch_type", "Data Channel " + "ABCDEFGH"[number("nmlk", b) - 4]), ("header_cts", "=%d" % b["j"]), ("payload", "=%02X" % number("ihgfedcb", b)),
               ("sleep", "=LVDS sleep mode request" if b["a"] else "=No LVDS sleep mode request")],
    host=host, never=("warning",),
    note="data channels only, because the decoder shows some control words by name; frames with ten equal bits in a row are left out, there the decoder gives up")

# ---------------------------------------------------------------- one wire with a code of its own
CASES["dali"] = Case(dict(dali="dali"), lambda b: [("raw", "%02x" % number("ponmlkji", b)), ("raw", "%02x" % number("hgfedcba", b))])
CASES["dsi"] = Case(dict(dsi="dsi"), lambda b: [("raw", "%02x" % number("hgfedcba", b))])


def seconds(bits):
    """The levels of these bits in tenths of a second. A one is a pulse of 0.2 s, and a zero is one
    of 0.1 s."""
    return [x for bit in bits for x in ([1, 1] + [0] * 8 if bit else [1] + [0] * 9)]


def host(b, r):
    """A time that a day has, with its two parity bits."""
    minute, hour = r.randrange(60), r.randrange(24)
    b.update(zip("abcdefg", [minute % 10 >> i & 1 for i in range(4)] + [minute // 10 >> i & 1 for i in range(3)]))
    b.update(zip("ijklmn", [hour % 10 >> i & 1 for i in range(4)] + [hour // 10 >> i & 1 for i in range(2)]))
    b["h"], b["o"] = parity("abcdefg", b), parity("ijklmn", b)


CASES["dcf77"] = Case(
    dict(data="data"),
    lambda b: [("minute", "=Minutes: %d" % (number("dcba", b) + 10 * number("gfe", b))), ("minute-parity", "OK"), ("hour", "=Hours: %d" % (number("lkji", b) + 10 * number("nm", b))), ("hour-parity", "OK")],
    host=host, before=[0] * 20 + seconds([0] * 15 + [0, 0, 0, 1, 0])[:-2],
    note="the drawing has seconds 20 to 35 and the decoder waits for the start of a minute, so seconds 59 to 19 were put in front; only times that a day has")


def manchester(bits):
    """The Manchester code: each bit is two half bits, 01 for a one and 10 for a zero."""
    return [y for x in bits for y in ((0, 1) if x else (1, 0))]


def tag(b):
    """The rest of an EM4100 tag: the data 12345678 with a parity bit for each row, then the parity
    bits of the four columns."""
    rows = [x for n in range(1, 9) for x in [n >> 3 & 1, n >> 2 & 1, n >> 1 & 1, n & 1, bin(n).count("1") & 1]]
    columns = [b[p] ^ b[q] ^ (sum(n >> s & 1 for n in range(1, 9)) & 1) for p, q, s in zip("jihg", "edcb", (3, 2, 1, 0))]
    return manchester(rows + columns + [0, 1])


def host(b, r):
    """The parity bits of the two rows."""
    b["f"], b["a"] = parity("jihg", b), parity("edcb", b)


CASES["em4100"] = Case(
    dict(data="data"),
    lambda b: [("header", "Header"), ("version-customer", "%X" % number("jihg", b)), ("version-customer", "%X" % number("edcb", b)), ("tag", "Tag: %02X12345678" % number("jihgedcb", b))],
    options=dict(polarity="active-low"), host=host, never=("rowparity-err", "colparity-err"), rest=0, after=tag,
    note="read with the polarity that sigrok calls active-low, while the comment in the drawing says active-high; the drawing ends after the version number, so the rest of the tag was put behind it (data 12345678)")
CASES["em4305"] = Case(dict(data="field"), lambda b: [("opcode", "Read word"), ("address", "%d" % number("dcba", b))], host=lambda b, r: b.update(e=parity("abcd", b)),
                       after=[1] * 80 + [0] * 7 + [1] * 20, note="not read: the decoder only takes commands of 50 or 57 bits apart, log in and write a word, and this one reads a word")


def host(b, r):
    """Seven random bits in the Miller code, where a one changes the level in the middle of the bit,
    and a zero after another zero changes it at the start."""
    b["value"], before = r.randrange(128), 0
    for i in range(7):
        x = b["value"] >> i & 1
        b["acegikm"[i]], b["bdfhjln"[i]] = int(bool(x or before)), 1 - x
        before = x
    b["o"] = before


CASES["miller"] = Case(dict(data="data"), lambda b: [("bitstring", " ".join(re.findall(".{1,4}", "0" + "".join(str(b["value"] >> i & 1) for i in range(7)) + "0")))], host=host)
CASES["morse"] = Case(dict(data="key"), lambda b: [("word", "PARIS")])
CASES["ook"] = Case(dict(data="tx"), lambda b: [("1111", "=1")] * 8 + [("1111", "=%d" % b[x]) for x in "xwvutsrqponmlkjihgfedcba"], strict=("1111",),
                    note="if the last bit is a zero, the decoder adds a one at the end, because the carrier goes off there")


def host(b, r):
    """A header, a message of one byte and their checksum, each with eight data bits and a parity
    bit, in a code where a one changes the level in the middle of the bit."""
    high, low = r.choice([x for x in range(0x20) if x != 6]), r.randrange(256)
    b["value"] = (high, low, high ^ low)
    for byte, letters in zip(b["value"], ("abcdefgh", "ijklmnop", "qrstuvwx")):
        s = b["drawing"]
        level = int(s[s.index(letters[0]) - 1] == "-")
        for i, c in enumerate(letters):
            b[c] = level ^ byte >> i & 1
            level = 1 - b[c]


CASES["qi"] = Case(dict(qi="qi"), lambda b: [("byte-data", "%02x" % x) for x in b["value"]] + [("packet-checksum-ok", "OK")], host=host, never=("packet-checksum-err", "byte-error"),
                   note="all headers up to 0x1f, which have a message of one byte, but for 0x06, where the decoder breaks down with an error of its own")
CASES["rc_encode"] = Case(dict(data="dout"), lambda b: [("bit-" + {0: "0", 3: "1", 1: "f", 2: "U"}[2 * b[x] + b[y]], "") for x, y in zip("acegikmoqsuw", "bdfhjlnprtvx")] + [("bit-sync", "")])
CASES["rgb_led_ws281x"] = Case(dict(din="din"), lambda b: [("rgb", "#%08x" % number(LETTERS[::-1], b)), ("reset", "RESET")], options=dict(wireorder="RGBW", textorder="wire"), samples=16,
                               note="not read: a one is high for half of the bit, and the decoder wants more than half; the data sheet allows it. The drawing in decode/corrected has other times and is read")


def host(b, r):
    """A left subframe with a random sample, marked as valid, in the same kind of code."""
    sample, validity, user, channel = r.randrange(1 << 16), 0, r.randrange(2), r.randrange(2)
    bits = [sample >> i & 1 for i in range(16)] + [validity, user, channel]
    s = b["drawing"]
    level = int(s[s.index("a") - 1] == "-")
    for x, c in zip(bits + [sum(bits) & 1], "abcdefghijklmnopqrs"):
        b[c] = level ^ x
        level = 1 - b[c]
    b["value"] = (sample, validity, user, channel)


def right():
    """A right subframe with the sample 0x1234, as levels of half a bit."""
    bits, level, out = [0] * 8 + [0x1234 >> i & 1 for i in range(16)] + [0, 0, 0], 0, [1, 1, 1, 0, 0, 1, 0, 0]
    for x in bits + [sum(bits) & 1]:
        out += [1 - level, 1 - level ^ x]
        level = 1 - level ^ x
    return out


CASES["spdif"] = Case(dict(data="spdif"),
                      lambda b: [("preamble", "Preamble M"), ("sample", "0x%x00" % b["value"][0]), ("validity", "=V"), ("subcode", "=S: %d" % b["value"][2]), ("chan_stat", "=C: %d" % b["value"][3])],
                      host=host, times=2, between=right(), samples=16, note="the drawing is a left subframe; it was played twice with the same right one behind each, because a stream has both; only samples that are marked as valid")

# ---------------------------------------------------------------- infrared
CASES["ir_irmp"] = Case(dict(ir="ir"), lambda b: [("packet", "NOKIA (16), Address 0x%04x, Command: 0x%04x" % (number("ponmlkji", b), number("hgfedcba", b)))],
                        note="IRMP calls the protocol NOKIA; its address is the four address bits and the four subcode bits")
CASES["ir_nec"] = Case(dict(ir="ir"), lambda b: [("leader-code", "Leader"), ("addr", "0x04"), ("addr-inv", "0xFB"), ("cmd", "0x08"), ("cmd-inv", "0xF7"), ("stop-bit", "Stop")], never=("warning",))
CASES["ir_rc5"] = Case(dict(ir="ir"), lambda b: [("togglebit-%d" % b["l"], "Togglebit: %d" % b["l"]), ("address", "Address: %d" % number("kjihg", b)), ("command", "Command: %d" % number("fedcba", b))])
CASES["ir_rc6"] = Case(dict(ir="ir"), lambda b: [("sync", "Synchronisation"), ("startbit", "Startbit"), ("field", "Field: 0"), ("togglebit", "Toggle: %d" % b["q"]),
                                                 ("address", "%02X" % number("ponmlkji", b)), ("command", "%02X" % number("hgfedcba", b))])
CASES["ir_sirc"] = Case(dict(ir="ir"), lambda b: [("start", "Start"), ("command", "0x15"), ("address", "0x01")], never=("warning",))

# ---------------------------------------------------------------- pulses, motors, displays
CASES["graycode"] = Case(dict(d0="enc_a", d1="enc_b"), lambda b: [("count", "=%d" % (x if b["a"] else -x)) for x in (1, 2, 3, 4)], times=2,
                         note="played twice, because the decoder shows a count when the next one comes")


def host(b, r):
    """One of the 31 widths: so many ones, and then zeros."""
    b["value"] = r.randrange(31)
    b.update({c: int(i < b["value"]) for i, c in enumerate("abcdefghijklmnopqrstuvwxyz0123")})


CASES["pwm"] = Case(dict(data="pwm"), lambda b: [("duty-cycle", "%f%%" % (100 * (1 + b["value"]) / 32)), ("period", "39.7"), ("frequency", "25.202 kHz")], host=host, times=2,
                    note="played twice, because the decoder measures from one rising edge to the next; the 31 widths that the comment in the drawing names")
SEGMENTS = {"0": "abcdef", "1": "bc", "2": "abdeg", "3": "abcdg", "4": "bcfg", "5": "acdfg", "6": "acdefg", "7": "abc", "8": "abcdefg", "9": "abcdfg"}


def host(b, r):
    """One of the ten digits."""
    b["value"] = r.choice("0123456789")
    b.update({c: int(c in SEGMENTS[b["value"]]) for c in "abcdefg"})


CASES["seven_segment"] = Case(dict(a="seg_a", b="seg_b", c="seg_c", d="seg_d", e="seg_e", f="seg_f", g="seg_g", dp="dp"),
                              lambda b: [("decoded-digit", "=" + b["value"] + ("." if b["h"] else ""))], host=host,
                              note="the ten digits, with and without the point")
CASES["stepper_motor"] = Case(dict(step="step", dir="dir"), lambda b: [("speed", "=3125 steps/s"), ("position", "=%d steps" % (15 if b["a"] else -15))])
