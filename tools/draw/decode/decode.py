#!/usr/bin/env python3
"""Lean checks the pins against the drawing. Does sigrok decode the intended message?

    decode.py <directory of library.sh> [drawing ...] [--values N] [--flip] [--jobs N] [--drawings DIR] [--out FILE.tsv]
    decode.py <directory of library.sh> --show <drawing> [--seed N]                 everything that the decoder says
    decode.py <directory of library.sh> --shipped                                   the traces of the shipped programs

A drawing becomes a file of samples. Every letter gets a random bit, cases.py works out the bits
that are the host's job, and cells that the drawing leaves open get random levels. A value counts as
read if the decoder prints everything that `want` in cases.py computes from the letters, each kind
of annotation in this order, and nothing of the kinds in `never`. What else it prints doesn't
matter. Each drawing gets N values, 100 by default. If a drawing was played more than once, got
something in front or behind, or if some values were left out, cases.py and the table say so.

--flip checks the check: one letter of each value is wrong in all its cells (or one cell, if the
drawing has no letters), and then the decoder's words shouldn't fit any more. The numbers in
SIGROK.md are from `--flip --values 25`.

It ends with an error if a drawing is read that cases.py calls `not read`, or the other way around.
"""
import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

from cases import CASES, LETTERS

HERE = pathlib.Path(__file__).resolve().parent
DRAWINGS = HERE.parent / "sigrok"
SCENARIOS = HERE.parents[2] / "scenarios"
CLOCK = 25_000_000                                                       # the chip's clock in Hz, which the cells count


def read(path):
    """The number of clocks in a cell, and the lines of a drawing: (out, in or pull; pin; name;
    cells)."""
    cell, lines = 1, []
    for text in path.read_text().splitlines():
        w = text.split("#")[0].split()
        if w and w[0] == "cell":
            cell = int(w[1])
        elif w and w[0] in ("out", "in", "pull"):
            lines.append((w[0], int(w[1]), w[2], w[3]))
    return cell, lines


def levels(lines, b, r, released, unknown):
    """{name: [level in each cell]}. Lines on the same pin are one wire. An open cell with a random
    level is a pair, the level before it and its own. No output changes before the clock edge that
    makes it change, so the first sample of the cell is still the old level."""
    wires, out = collections.defaultdict(list), {}
    for role, pin, name, cells in lines:
        wires[pin].append((role, name, cells))

    def level(c):
        """The level in a cell with this character, or None if it isn't one."""
        if c in "-_":
            return int(c == "-")
        return b[c] if c in LETTERS else 1 - b[c.lower()] if c.lower() in LETTERS else None
    for drawn in wires.values():
        name, row = drawn[0][1], []
        for k in range(len(drawn[0][2])):
            chip = device = None
            free = True
            for role, _, cells in drawn:
                c = cells[k]
                if role == "in":
                    device = "?" if c in "?:" else level(c)
                elif c == "?":
                    chip, free = "?", False
                elif c != ".":
                    chip = level(c)
                    free = role == "pull" and chip == 1
            if len(drawn) == 1 and drawn[0][0] == "in":
                row.append(device)
            elif not free:
                row.append(chip)
            else:
                row.append(released.get(name, 1) if device is None else device if chip in (None, 1) else 0)
        how = unknown.get(name)
        for k, x in enumerate(row):
            if x == "?":
                if how:
                    row[k] = how(k, b)
                else:
                    before = row[k - 1][1] if k and isinstance(row[k - 1], tuple) else row[k - 1] if k else None
                    x = r.randrange(2)
                    row[k] = (x if before is None else before, x)
        out[name] = row
    return out


def wave(name, path, seed, flip):
    """One value of a drawing: the payload, the samples per second, the bytes per sample, the
    channels in the order of their bits, and the samples."""
    case, r = CASES[name], random.Random(f"{name} {seed}")
    cell, lines = read(path)
    b = {c: r.randrange(2) for c in LETTERS}
    b["drawing"] = lines[0][3]
    if case.host:
        case.host(b, r)
    shown, wrong = dict(b), random.Random(f"wrong {name} {seed}")
    used = sorted({c.lower() for line in lines for c in line[3] if c.lower() in LETTERS})
    if flip and used:
        c = wrong.choice(used)
        shown[c] = 1 - shown[c]
    played = [levels(lines, shown, r, case.released, case.unknown) for _ in range(case.times)]
    if flip and not used:                                                # a fixed message: one cell between the first and the last change of a line is wrong is wrong
        row = played[0][wrong.choice(sorted(set(case.wires.values())))]
        change = [k for k in range(1, len(row)) if row[k] != row[k - 1]]
        k = wrong.randrange(change[0], change[-1] + 1)
        row[k] = 1 - row[k]
    samples = case.samples or max(10, min(cell // 25, 1000))
    first, last = lambda x: x[0] if isinstance(x, tuple) else x, lambda x: x[1] if isinstance(x, tuple) else x
    rows = {}
    for n in played[0]:
        row = [x for p in played for x in p[n] + case.between]
        rows[n] = (case.before or [last(row[0])] * case.rest) + row + (case.after(b) if callable(case.after) else case.after or [last(row[-1])] * case.rest)
    size, data = 1 if len(case.wires) <= 8 else 2, bytearray()
    for column in zip(*(rows[n] for n in case.wires.values())):
        old, new = (sum(part(x) << i for i, x in enumerate(column)).to_bytes(size, "little") for part in (first, last))
        data += old + new * (samples - 1)
    return b, round(CLOCK * samples / cell), size, list(case.wires), bytes(data)


def ask(library, decoder, rate, size, channels, data, options):
    """What the decoder says, [(first sample, last sample, class, text)], and its message if it
    breaks down."""
    with tempfile.NamedTemporaryFile(suffix=".bin") as f:
        f.write(data)
        f.flush()
        cmd = [library / "decode", library / "libsigrokdecode" / "decoders", decoder, rate, f.name, size, *(f"{c}={i}" for i, c in enumerate(channels)), "-o", *(f"{k}={v}" for k, v in options.items())]
        env = {**os.environ, "LD_LIBRARY_PATH": str(library / "build"), "PYTHONDONTWRITEBYTECODE": "1"}
        r = subprocess.run([str(x) for x in cmd], capture_output=True, text=True, env=env, timeout=600)
    if r.returncode == 2 or r.returncode < 0:
        sys.exit(f"{decoder}: exit {r.returncode}: {r.stderr}")
    return [tuple(line.split("\t")) for line in r.stdout.splitlines()], r.stderr.splitlines()[0] if r.returncode else ""


def fits(want, text):
    """Whether this text of the decoder is what we want (see cases.py for `=` and `~`)."""
    if want[:1] == "~":
        return re.fullmatch(want[1:], text, re.I) is not None
    if want[:1] == "=":
        return text.lower() == want[1:].lower()
    before, after = r"(?<![0-9A-Za-z.+-])" if want[:1].isalnum() else "", r"(?![0-9A-Za-z])" if want[-1:].isalnum() else ""
    return re.search(before + re.escape(want) + after, text, re.I) is not None


def missing(case, b, said):
    """What the decoder should have said and hasn't, and what it shouldn't have said."""
    bad = [f"{x[2]}: {x[3]}" for x in said if x[2] in case.never]
    want = case.want(b)
    for group in dict.fromkeys(w[0] for w in want):
        texts, wanted = [x[3] for x in said if x[2] in group.split("|")], [w for w in want if w[0] == group]
        rest = iter(texts)
        bad += [f"no {w[0]}: {w[1]}" for w in wanted if not any(fits(w[1], t) for t in rest)]
        if group in case.strict and not all(fits(w[1], t) for w, t in zip(wanted, texts)):
            bad.append(f"{group}: something before or in between")
    return bad


def value(library, drawings, name, seed, flip=False):
    """Play one value of a drawing to its decoder: the payload, what the decoder said, and what was
    wrong with it."""
    b, rate, size, channels, data = wave(name, drawings / f"{name}.txt", seed, flip)
    said, broken = ask(library, name, rate, size, channels, data, CASES[name].options)
    return b, said, ([broken] if broken else []) + missing(CASES[name], b, said)


# The traces of our own programs: the scenario, the decoder, which GPIO goes to which channel,
# samples per second, options, and what lean/Corollary/Scenarios sends and receives in it, in the
# decoder's words. The JTAG scenario isn't here. It shifts words without a walk through the states
# of the TAP controller (JTAG's state machine), so the decoder has nothing to say about it.
SHIPPED = [
    ("uart_tx", "uart", dict(tx=1), CLOCK, dict(baudrate=round(CLOCK / 24)), {"tx-data": ["55", "A3", "00", "FF"]}),
    ("uart_rx", "uart", dict(rx=2), CLOCK, dict(baudrate=round(CLOCK / 24)), {"rx-data": ["5A", "00", "FF", "81"]}),
    ("uart_duplex", "uart", dict(rx=2, tx=1), CLOCK, dict(baudrate=round(CLOCK / 24)), {"tx-data": ["3C", "A5"], "rx-data": ["96", "01"]}),
    ("i2c", "i2c", dict(scl=6, sda=5), CLOCK, {}, {"address-write": ["42"], "data-write": ["12", "34"], "address-read": ["42"], "data-read": ["A5", "3C"]}),
    ("i2c_fast", "i2c", dict(scl=2, sda=3), CLOCK, {}, {"address-write": ["42"], "data-write": ["12", "34"], "address-read": ["42"], "data-read": ["A5", "3C"]}),
    ("spi_loopback", "spi", dict(clk=7, mosi=5, miso=6), CLOCK, {}, {"mosi-data": ["9C", "0F", "81"], "miso-data": ["9C", "0F", "81"]}),
    ("spi_link", "spi", dict(clk=7, mosi=5, miso=6, cs=4), CLOCK, {}, {"mosi-data": ["9C", "0F", "81"], "miso-data": ["5A", "C3", "7E"]}),
    ("swd", "swd", dict(swclk=12, swdio=3), CLOCK, {}, {"ack": ["OK"] * 4, "data": ["0x12345678", "0x2ba01477", "0x20000400", "0xe000ed00"]}),
    ("can_tx", "can", dict(can_rx=13), CLOCK, dict(nominal_bitrate=1000000), {"id": ["0x123", "0x7ff"], "data": ["0xa5", "0x00", "0xff"]}),
    ("ps2_rx", "ps2", dict(clk=16, data=15), CLOCK, {}, {"word": ["1c", "f0", "55"], "parity-err": ["Parity error"]}),
    # 42 clocks are the 562.5 us of a burst, and 16 clocks are one bit of USB at 1.5 Mbit/s
    ("nec_rx", "ir_nec", dict(ir=15), round(42 / 562.5e-6), {}, {"addr": ["0x04", "0x04"], "cmd": ["0x08", "0xF7"]}),
    ("ws2812", "rgb_led_ws281x", dict(din=7), CLOCK, dict(textorder="wire"), {"rgb": ["#ff0080", "#123456"]}),
    ("usb", "usb_signalling", dict(dp=5, dm=6), 24_000_000, dict(signalling="low-speed"), {"byte": ["c3 12 34", "4b ff ff"]}),
]


def usb_bytes(said):
    """The packets that sigrok's USB decoder has seen, as bytes. It gives single bits: SYNC, then
    the bytes with the lowest bit first."""
    packets, bits = [], ""
    for *_, group, text in said:
        if group == "sop":
            bits = ""
        elif group == "bit":
            bits += text
        elif group == "eop":
            packets.append(" ".join(f"{int(bits[i:i + 8][::-1], 2):02x}" for i in range(8, len(bits) - 7, 8)))
    return packets


def shipped(library):
    """Play the traces of our own programs to the decoders."""
    good = 0
    for name, decoder, pins, rate, options, want in SHIPPED:
        rows = [r[-1] for r in json.loads((SCENARIOS / f"{name}.trace.json").read_text())["rows"]]
        if name == "can_tx":                                             # the pin is low until the program is loaded, and the decoder takes that for an error
            rows = rows[next(k for k, r in enumerate(rows) if r >> 13 & 1):]
        said, broken = ask(library, decoder, rate, 1, list(pins), bytes(sum((r >> g & 1) << i for i, g in enumerate(pins.values())) for r in rows), options)
        text = {g: usb_bytes(said) if g == "byte" else [x[3] for x in said if x[2] == g] for g in want}
        rest = {g: iter(t) for g, t in text.items()}
        ok = not broken and all(any(fits(x, t) for t in rest[g]) for g, w in want.items() for x in w)
        good += ok
        print(f"{name}\t{decoder}\t{'read' if ok else 'NOT READ'}\t" + "; ".join(f"{g}: {', '.join(t)}" for g, t in text.items()) + broken)
    print(f"traces read: {good} of {len(SHIPPED)}")
    return good < len(SHIPPED)


def main():
    """Read the command line and play the drawings."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("library", type=pathlib.Path)
    ap.add_argument("drawing", nargs="*")
    ap.add_argument("--values", type=int, default=100)
    ap.add_argument("--flip", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--drawings", type=pathlib.Path, default=DRAWINGS)
    ap.add_argument("--out", type=pathlib.Path, default=None)
    ap.add_argument("--show", action="store_true")
    ap.add_argument("--shipped", action="store_true")
    ap.add_argument("--seed", type=int, default=1)
    a = ap.parse_intermixed_args()                                      # so that a drawing can come after an option, as in `--show can`
    library = a.library.resolve()
    if a.shipped:
        return shipped(library)
    names = a.drawing or sorted(CASES)
    if a.show:
        for name in names:
            b, said, bad = value(library, a.drawings, name, a.seed, a.flip)
            print(f"== {name}: {'read' if not bad else 'not read, ' + '; '.join(bad[:6])}")
            for x in said:
                print("  ", *x)
        return None
    if a.flip:
        names = [n for n in names if not CASES[n].note.startswith("not read")]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        got = {n: [pool.submit(value, library, a.drawings, n, s, a.flip) for s in range(1, a.values + 1)] for n in names}
        rows, right, other = [["drawing", "wrong values noticed" if a.flip else "values read", "of", "remark"]], 0, []
        for n in names:
            bad = [f.result()[2] for f in got[n]]
            k = sum(map(bool, bad)) if a.flip else sum(not x for x in bad)
            right += k if a.flip else k == a.values
            if not a.flip and (k == a.values) == (CASES[n].note.startswith("not read") and a.drawings == DRAWINGS):
                other.append(n)
            rows.append([n, k, a.values, "" if a.flip else CASES[n].note])
            print(f"{n}: {k} of {a.values}" + ("" if a.flip or k == a.values else f"; {'; '.join(next(x for x in bad if x)[:3])}"), flush=True)
    if a.out:
        a.out.write_text("\n".join("\t".join(map(str, r)) for r in rows) + "\n")
    if a.flip:
        print(f"wrong values noticed: {right} of {len(names) * a.values}")
    else:
        print(f"drawings read: {right} of {len(names)}" + (f"; not as cases.py says: {', '.join(other)}" if other else ""))
    return bool(other)


if __name__ == "__main__":
    sys.exit(main())
