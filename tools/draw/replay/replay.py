#!/usr/bin/env python3
"""Convert a VCD recording to words for the waveform player in lean/Wave/Player.lean.

    replay.py words RECORDING.vcd [--signal NAME ...] [--out WORDS.json]     the program and the words for the host
    replay.py play  RECORDING.vcd [--signal NAME ...] [--out PINS.vcd]       and what the Verilog in src/ does with them, in Icarus Verilog
    replay.py check [--words 100] [--seed 1]                                 random waveforms on one pin and on eight, for several hosts (see below)
    replay.py can LIBRARY [--frames 20] [--seed 1]                           CAN frames with stuffed bits: recorded, played, and read from the pins by sigrok's decoder

One signal goes to GPIO 1 in steps of 11 clocks, which are 440 ns at 25 MHz. Two to eight signals go
to GPIO 0 to 7 in steps of 88 clocks, 3.52 us. A step has the level that the recording has in its
middle. So an edge moves by half a step at most, and a pulse that is shorter than a step can get
lost. The script says how much of that has happened. `z` counts as high, and `x` as the level before
it.

Lean proves for every waveform that the pins show these steps, from reset on. The host can send one
word every 352 clocks (`Player.every_waveform`), or at any times at which the chip's FIFO, which has
four places, doesn't overflow or run dry (`Player.every_waveform_fed`). `play` has a host of the
first kind. `check` has one with this fixed pace, one with a random rhythm, and four that go to the
very ends of what the theorem allows. Two of those go one clock beyond it, and then the waveform has
to break. It compares every level with the pins of the Verilog.

LIBRARY is the directory of ../decode/library.sh. Icarus Verilog is `iverilog` and `vvp`, in the
directory IVERILOG if that is set.
"""
import argparse
import fractions
import json
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CLOCK = 25_000_000
PROGRAMS = json.loads((HERE / "player.json").read_text())                # Player.lean writes this file


def read(path):
    """The signals of one bit in a VCD file, {name: [(seconds, level)]}, and the time at which it
    ends."""
    head, _, body = path.read_text(errors="replace").partition("$enddefinitions")
    scale = re.search(r"\$timescale\s+(\d+)\s*([munpf]?s)\s+\$end", head)
    if not scale:
        sys.exit(f"{path}: no VCD file, or one without a time scale")
    tick = fractions.Fraction(int(scale[1]), 1000 ** ["s", "ms", "us", "ns", "ps", "fs"].index(scale[2]))
    names, scope = {}, []
    for kind, rest in re.findall(r"\$(scope|upscope|var)\b(.*?)\$end", head, re.S):
        w = rest.split()
        if kind == "scope":
            scope.append(w[1])
        elif kind == "upscope":
            scope.pop()
        elif w[1] == "1":
            names.setdefault(w[2], []).append(".".join([*scope, w[3]]))
    changes, now, words = {i: [] for i in names}, 0, iter(body.split()[1:])
    for w in words:
        if w[0] == "#":
            now = int(w[1:])
        elif w == "$comment":
            next(x for x in words if x == "$end")
        elif w[0] in "bBrR":
            w = w[-1] + next(words)
        if w[0] in "01zZ" and w[1:] in changes:
            changes[w[1:]].append((now * tick, int(w[0] != "0")))
    return {n: changes[i] for i, ns in names.items() for n in ns}, now * tick


def steps(changes, end, step):
    """The level in the middle of each step, how far an edge has moved at most, and how many edges
    are lost."""
    out, level, k, edges = [], changes[0][1] if changes else 1, 0, []
    for t, x in changes:                                                 # of several changes at the same time the last one counts
        if edges and edges[-1][0] == t:
            edges.pop()
        edges.append((t, x))
    edges = [e for e, before in zip(edges, [(None, level), *edges]) if e[1] != before[1]]
    moved = 0
    for s in range(max(1, -(-end // step))):
        while k < len(edges) and edges[k][0] <= (s + fractions.Fraction(1, 2)) * step:
            level = edges[k][1]
            k += 1
        if out and out[-1] != level:
            moved = max(moved, abs(s * step - edges[k - 1][0]))
        out.append(level)
    return out, moved, len(edges) - sum(a != b for a, b in zip(out, out[1:]))


def pack(rows):
    """The words for the host, with the first step of each word at the bottom. `rows` has the levels
    of each pin. The last level fills up the last word, and pins without a signal are high."""
    pins = 1 if len(rows) == 1 else 8
    n = 32 // pins                                                       # steps in a word
    long = -(-len(rows[0]) // n) * n
    rows = [r + r[-1:] * (long - len(r)) for r in rows] + [[1] * long] * (pins - len(rows))
    return [sum(rows[q][i + k] << (pins * k + q) for k in range(n) for q in range(pins)) for i in range(0, long, n)], rows


def looks(p, a):
    """The first clock from `a` on in which the machine looks for a word."""
    return -(-a // p["image"]["config"]["clkdiv"]) * p["image"]["config"]["clkdiv"]


def pace(p, n):
    """The host of `Player.every_waveform`. It queues no word before the machine is on. Returns this
    number, then for each of the `n` words the clock after the switch in which it is there (`feed`
    in Lean), and the clock in which the first level begins."""
    return 0, [326 + p["word every"] * i for i in range(n)], p["first"]


def rhythm(p, n, r):
    """A random host of `Player.every_waveform_fed`. It queues up to four words. Each of the others
    is there at the latest when its frame begins, but not before the FIFO has room for it (`OnTime`
    in Lean)."""
    queued = min(n, r.randrange(5))
    there = [0] * queued or [r.randrange(326, 1000)]
    begin = looks(p, there[0])
    for i in range(len(there), n):
        early, late = max(there[-1] + 326, begin + p["word every"] * (i - 4) + 1), begin + p["word every"] * i
        there.append(r.choice([early, late, r.randint(early, late)]))
    return queued, there, begin + p["first"] - looks(p, 326)


def window(p, n=24, k=20):
    """Four hosts that queue four words: one sends each word at the last moment, one as soon as
    there is room for it, and two do the same but send word `k` one clock beyond that. With each of
    them comes whether the waveform has to be right."""
    late, early = [0] * 4, [0] * 4
    for i in range(4, n):
        late.append(p["word every"] * i)
        early.append(max(early[-1] + 326, p["word every"] * (i - 4) + 1))
    assert early[k] == p["word every"] * (k - 4) + 1
    return [("each at the last moment", late, True), (f"and word {k} a clock later", [*late[:k], late[k] + 1, *late[k + 1:]], False),
            ("each as soon as there is room", early, True), (f"and word {k} a clock earlier", [*early[:k], early[k] - 1, *early[k + 1:]], False)]


def session(p, words, queued, there):
    """SCK, MOSI and CS_n in every clock from the end of reset on, as in `bootThen` in lean/Wave:
    the writes that load the program, the queued words, the write that switches the machine on, and
    then the other words, each in the clock that `there` says, counted from the switch."""
    def write(register, value):
        """The levels of the three pins for one write of a register."""
        bits = f"{1 << 39 | register << 32 | value:040b}"
        return [0] * 3 + [x for b in bits for x in [2 * int(b)] * 4 + [2 * int(b) + 1] * 4] + [4] * 3
    out = [x for w in [*p["writes"], *([p["fifo"], w] for w in words[:queued]), p["switch on"]] for x in write(*w)]
    on = len(out) - 3                                                    # `onClock` in Lean: the machine is on three clocks before the write is over
    for w, t in zip(words[queued:], there[queued:]):
        out += [4] * (on + t - 323 - len(out)) + write(p["fifo"], w)     # a word is there 323 clocks after its write begins
    return out + [4] * (on + p["word every"] * (len(words) + 5) + there[0] - len(out)), on


def simulate(p, words, queued, there):
    """The levels of GPIO 0 to 7 in the Verilog, clock by clock from the one in which the machine is
    on, or None where the chip doesn't drive the pin. All other inputs are high."""
    (pins, on), tool = session(p, words, queued, there), lambda name: str(pathlib.Path(os.environ.get("IVERILOG", "")) / name)
    if len(pins) > 1 << 21:                                              # the test bench has memory for so many
        sys.exit(f"{len(pins):,} clocks are too many for the simulation, it takes {1 << 21:,}")
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        (d / "in").write_text("".join(f"{0xF8 | x:02x}ff\n" for x in pins))
        subprocess.run([tool("iverilog"), "-g2012", "-o", d / "tb.vvp", ROOT / "tools/rtl/sim/tb.v", *sorted((ROOT / "src").glob("*.sv"))], check=True)
        subprocess.run([tool("vvp"), "tb.vvp", "+in=in", "+out=out", f"+n={len(pins)}"], cwd=d, check=True, stdout=subprocess.DEVNULL)
        rows = [line.split() for line in (d / "out").read_text().splitlines()]
    assert len(rows) == len(pins)
    return [[int(o, 16) >> q & 1 if int(oe, 16) >> q & 1 else None for q in range(8)] for o, oe, *_ in rows[on:]]


def compare(p, rows, pins, first):
    """In how many clocks a pin isn't at the level that the theorem gives, and how many clocks we
    looked at. The first level begins in clock `first`."""
    pin = 1 if len(rows) == 1 else 0                                     # the pin of the first signal
    wrong = sum(any(pins[first + p["step"] * s + j][pin + q] != r[s] for q, r in enumerate(rows)) for s in range(len(rows[0])) for j in range(p["step"]))
    return wrong, p["step"] * len(rows[0])


def convert(path, wanted):
    """The program for a recording, the names of its signals, the levels and the words. `wanted` has
    names of signals, or it's empty for all of them."""
    signals, end = read(path)
    names = wanted or list(signals)
    found = [[n for n in signals if n == w or n.endswith("." + w)] for w in names]
    for w, f in zip(names, found):
        if len(f) != 1:
            sys.exit(f"{w}: {len(f) or 'no'} signals of one bit with this name; there are {', '.join(signals)}")
    if len(found) > 8:
        sys.exit(f"{len(found)} signals of one bit, and there is room for 8: choose some with --signal")
    name = "player" if len(found) == 1 else "player8"
    p, rows = PROGRAMS[name], []
    step = fractions.Fraction(p["step"], CLOCK)
    for (n,) in found:
        row, moved, gone = steps(signals[n], end, step)
        rows.append(row)
        print(f"{n}: {len(row):,} steps of {float(step * 10 ** 9):g} ns on GPIO {len(rows) - (name == 'player8')}, an edge moves by at most {float(moved * 10 ** 9):.0f} ns, edges lost: {gone}")
    words, rows = pack(rows)
    print(f"{len(words):,} words, one every {p['word every']} clocks")
    return p, [n for n, in found], rows, words


def vcd(names, rows, clocks):
    """A VCD file with these levels, each of them `clocks` clocks of the chip long."""
    mark = [chr(33 + q) for q in range(len(names))]
    out = ["$timescale 1ns $end", "$scope module chip $end", *(f"$var wire 1 {m} {n.split('.')[-1]} $end" for m, n in zip(mark, names)), "$upscope $end", "$enddefinitions $end"]
    before = [2] * len(names)
    for k, now in enumerate(zip(*rows)):
        if list(now) != before:
            out += [f"#{k * clocks * 10 ** 9 // CLOCK}", *("z" + m if x is None else f"{x}{m}" for m, x, y in zip(mark, now, before) if x != y)]
        before = list(now)
    return "\n".join([*out, f"#{len(rows[0]) * clocks * 10 ** 9 // CLOCK}", ""])


def host(a):
    """`replay.py words`"""
    p, _, _, w = convert(a.recording, a.signal)
    if a.out:
        a.out.write_text(json.dumps({"image": p["image"], "word every": p["word every"], "words": w}, indent=1) + "\n")


def play(a):
    """`replay.py play`"""
    p, names, rows, w = convert(a.recording, a.signal)
    queued, there, first = pace(p, len(w))
    pins = simulate(p, w, queued, there)
    used = [1] if len(names) == 1 else range(len(names))
    if a.out:
        a.out.write_text(vcd(names, [[x[q] for x in pins[first:]] for q in used], 1))
    wrong, clocks = compare(p, rows[:len(names)], pins, first)
    print(f"on the pins of the Verilog: {wrong} of {clocks:,} clocks differ from these steps")
    return bool(wrong)


def check(a):
    """`replay.py check`"""
    bad = 0
    for name, p in sorted(PROGRAMS.items()):
        r = random.Random(f"{name} {a.seed}")
        w = [r.getrandbits(32) for _ in range(a.words)]
        n, pins = (4, 8) if name == "player8" else (32, 1)
        rows = [[x >> (pins * k + q) & 1 for x in w for k in range(n)] for q in range(pins)]
        for host, (queued, there, first) in (("one every 352 clocks", pace(p, len(w))), ("in a random rhythm", rhythm(p, len(w), r))):
            wrong, clocks = compare(p, rows, simulate(p, w, queued, there), first)
            bad += wrong
            print(f"{name}: {len(w)} random words, {host}, {queued} of them queued; {len(rows[0]):,} steps, {wrong} of {clocks:,} clocks differ")
        w = [r.getrandbits(32) for _ in range(24)]
        rows = [[x >> (pins * k + q) & 1 for x in w for k in range(n)] for q in range(pins)]
        for host, there, right in window(p):
            wrong, clocks = compare(p, rows, simulate(p, w, 4, there), p["first"] - looks(p, 326))
            bad += (wrong == 0) != right
            print(f"{name}: 24 random words, {host}: {wrong} of {clocks:,} clocks differ" + ("" if right else ", as they should"))
    return bool(bad)


def frame(identifier, data):
    """A CAN frame as it is on the bus, with its stuffed bits, the acknowledge of a receiver and the
    pause behind it. Also returns its CRC and how many bits were stuffed."""
    def msb(x, n):
        """The low `n` bits of `x`, the highest first."""
        return [x >> (n - 1 - i) & 1 for i in range(n)]
    bits, crc = [0, *msb(identifier, 11), 0, 0, 0, *msb(len(data), 4), *(b for x in data for b in msb(x, 8))], 0
    for b in bits:
        crc = (crc << 1) & 0x7FFF ^ (0x4599 if crc >> 14 ^ b else 0)
    out, run = [], 0
    for b in bits + msb(crc, 15):
        run = run + 1 if out and out[-1] == b else 1
        out.append(b)
        if run == 5:
            out.append(1 - b)
            run = 1
    return out + [1, 0, 1] + [1] * 10, crc, len(out) - len(bits) - 15


def can(a):
    """`replay.py can`: make random frames, write them as a recording, play it on the Verilog, and
    let sigrok read the pins."""
    sys.path.insert(0, str(HERE.parent / "decode"))
    from decode import ask
    r, bus, want, stuffed = random.Random(f"can {a.seed}"), [1] * 5, [], 0
    for _ in range(a.frames):
        identifier, data = r.randrange(0x7F0), [r.choice([r.randrange(256), 0, 255]) for _ in range(r.randrange(9))]
        bits, crc, s = frame(identifier, data)
        bus += bits + [1] * r.randrange(6)
        stuffed += s
        want.append((identifier, data, crc))
    with tempfile.TemporaryDirectory() as d:
        recording = pathlib.Path(d) / "can.vcd"
        recording.write_text(vcd(["can"], [bus + [1] * 5], CLOCK // 125_000))
        p, _, rows, w = convert(recording, ["can"])
    queued, there, first = pace(p, len(w))
    pins = simulate(p, w, queued, there)
    wrong, clocks = compare(p, rows, pins, first)
    samples = bytes(1 if x[1] is None else x[1] for x in pins[first:][::5])
    said, broken = ask(a.library.resolve(), "can", CLOCK // 5, 1, ["can_rx"], samples, {"nominal_bitrate": 125_000})
    got = []
    for _, _, kind, text in said:
        if kind == "sof":
            got.append([None, [], None])
        elif kind == "id":
            got[-1][0] = int(re.search(r"\d+", text)[0])
        elif kind == "data":
            got[-1][1].append(int(text.split(":")[1], 16))
        elif kind == "crc-sequence":
            got[-1][2] = int(text.split(":")[1], 16)
        elif kind == "warning":
            broken = broken or text
    right = sum(tuple(g) == x for g, x in zip(got, want)) if len(got) == len(want) else 0
    print(f"{wrong} of {clocks:,} clocks differ from the steps; {stuffed} stuffed bits")
    print(f"sigrok reads {right} of {len(want)} frames as they were made: identifier, data and CRC" + (f"; it says: {broken}" if broken else ""))
    return bool(wrong or broken or right != len(want))


def main():
    """Read the command line."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(required=True)
    for name, run in (("words", host), ("play", play)):
        s = sub.add_parser(name)
        s.add_argument("recording", type=pathlib.Path)
        s.add_argument("--signal", action="append")
        s.add_argument("--out", type=pathlib.Path)
        s.set_defaults(run=run)
    s = sub.add_parser("check")
    s.add_argument("--words", type=int, default=100)
    s.set_defaults(run=check)
    t = sub.add_parser("can")
    t.add_argument("library", type=pathlib.Path)
    t.add_argument("--frames", type=int, default=20)
    t.set_defaults(run=can)
    for x in (s, t):
        x.add_argument("--seed", type=int, default=1)
    a = ap.parse_args()
    return a.run(a)


if __name__ == "__main__":
    sys.exit(main())
