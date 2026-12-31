#!/usr/bin/env python3
"""Run `draw` programs in Icarus Verilog and compare the pins with the drawing.

    simulate.py <directory> [--rounds N] [--jobs N]

This doesn't use Lean. It reads the JSON files that `draw prove` writes (the program, the words and
the picture), sends the program through the SPI pins of `src/*.sv`, and looks at the pins in every
clock of the picture. In every round the payload is random, a `?` on an input has a random level in
every clock, and a break lasts a random number of clocks. At the end it reads the received words
back over SPI, and then plays the picture a second time with another payload, without a reset. The
theorem `on_pins` is only about the first time, so the two are counted separately. A file from
`draw hear` has several pictures. Then every round is a random sequence of them, while the host
writes and reads.

This is a test and not a proof. It tests whether we read the pictures the same way in Lean and here,
and the way from the theorems to the Verilog.
"""
import argparse
import concurrent.futures
import json
import pathlib
import random
import re
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
SOURCES = sorted((ROOT / "src").glob("*.sv"))
SCK = 8  # clocks in one period of SCK
DONE = SCK // 2 + 39 * SCK + 4  # a write takes effect three clocks after its last rising edge


def bit(c, payload):
    """The level of a cell with a letter, or None for any other cell."""
    if c.islower():
        return payload >> (ord(c) - 97) & 1
    if c.isupper():
        return 1 ^ payload >> (ord(c) - 65) & 1
    return payload >> (int(c) + 26) & 1 if c.isdigit() else None


def word(text, payload):
    """The value of a word, given as 32 characters, the highest bit first."""
    v = 0
    for c in text:
        b = bit(c, payload)
        v = v << 1 | ({"-": 1}.get(c, 0) if b is None else b)
    return v


class Session:
    """The input pins in every clock from reset on, and the registers that the host reads."""

    def __init__(self):
        self.rows, self.reads = [], []
        self.reset()

    def reset(self):
        """Six clocks of reset and ten more."""
        self.ext = 0xFFFFF
        self.idle(6, reset=True)
        self.idle(10)

    def row(self, sck=0, mosi=0, cs_n=1, reset=False):
        """One clock with these levels on the SPI pins."""
        self.rows.append((0 if reset else 1, (self.ext >> 15) << 3 | cs_n << 2 | mosi << 1 | sck, self.ext & 0xFF))

    def idle(self, n, reset=False):
        """`n` clocks without SPI."""
        for _ in range(n):
            self.row(reset=reset)

    def transfer(self, frame):
        """40 bits on the SPI port. Returns the first row."""
        first = len(self.rows)
        for i in range(39, -1, -1):
            for t in range(SCK):
                self.row(int(t >= SCK // 2), frame >> i & 1, 0)
        return first

    def write(self, addr, value):
        """Write a register. Returns the first row."""
        first = self.transfer(1 << 39 | addr << 32 | value & 0xFFFFFFFF)
        self.idle(8)
        return first

    def read(self, addr):
        """Read a register. The caller adds what it has to be."""
        self.reads.append((self.transfer(addr << 32), addr))
        self.idle(8)


def load(s, fw):
    """Write the registers that load a program into machine 0, as docs/REGISTERS.md describes it."""
    for a, w in enumerate(fw["words"]):
        s.write(0x40 + fw["origin"] + a, w)
    c = fw["config"]
    first_pins = c["pinctrl"] if fw["init_pinctrl"] is None else fw["init_pinctrl"]
    for addr, v in [(0x20, c["clkdiv"]), (0x21, c["execctrl"]), (0x22, c["shiftctrl"]), (0x25, first_pins)]:
        s.write(addr, v)
    for addr, v in [(0x26, c["crcpoly"]), (0x09, fw["oe_inv"]), (0x0A, fw["out_inv"]), (0x0D, fw["in_inv"])]:
        if v:
            s.write(addr, v)
    for w in fw["init"]:
        s.write(0x24, w)
    s.write(0x25, c["pinctrl"])
    s.write(0x23, fw["entry"])


def columns(d, rng):
    """The cells of all lines in every clock of the picture, with random lengths for the breaks."""
    text = d["lines"][0]["cells"]
    marks = [i - text[:i].count(":") - 1 for i, c in enumerate(text) if c == ":"]
    cells = [l["cells"].replace(":", "") for l in d["lines"]]
    clocks = []
    for c in range(len(cells[0])):
        n = d["cell"] + (d["lead"] if c == 0 else 0) + (rng.choice([0, 1, 2, 3, rng.randrange(60)]) if c in marks else 0)
        clocks += [[t[c] for t in cells]] * n
    return clocks


def levels(d, row, payload, rng):
    """The level of every input pin in one clock. A pin without an input line is high."""
    ext = 0xFFFFF
    for l, c in zip(d["lines"], row):
        if l["side"] == "in":
            v = rng.randrange(2) if c == "?" else {"_": 0, "-": 1, ".": 1}.get(c, bit(c, payload))
            ext = ext & ~(1 << l["pin"]) | v << l["pin"]
    return ext


def wanted(side, c, payload):
    """What the chip has to do with a pin: a level, "off", or None if it doesn't matter."""
    if c == "?":
        return None
    v = {"_": 0, "-": 1}.get(c, bit(c, payload))
    return "off" if c == "." or (side == "pull" and v == 1) else v


def put(s, checks, d, start, rows, payload, rng, frame):
    """A picture from row `start` on: set its input levels, and note what the output pins have to
    be."""
    for t, row in enumerate(rows):
        r, u, _ = s.rows[start + t]
        ext = levels(d, row, payload, rng)
        s.rows[start + t] = (r, (ext >> 15) << 3 | u & 7, ext & 0xFF)
        for l, c in zip(d["lines"], row):
            if l["side"] != "in" and wanted(l["side"], c, payload) is not None:
                checks.append((frame, start + t, l["pin"], wanted(l["side"], c, payload)))


def play(s, checks, d, start, payload, rng, frame):
    """The picture from row `start` on, the first or the second time, and then the words that the
    host has to find."""
    rows = columns(d, rng)
    while len(s.rows) < start + len(rows):
        s.row()
    put(s, checks, d, start, rows, payload, rng, frame)
    s.ext = levels(d, rows[-1], payload, random.Random(1))
    s.idle(4)
    s.read(0x03)
    s.reads[-1] += (len(d["get"]) << 4, 0xF0, frame)
    for t in d["get"]:
        s.read(0x14)
        s.reads[-1] += (word(t, payload), 0xFFFFFFFF, frame)


def twice(d, rng, rounds):
    """A file from `draw prove`: in every round the picture right after a reset, and then once more."""
    s, checks = Session(), []
    for _ in range(rounds):
        s.reset()
        load(s, d["firmware"])
        payload = rng.getrandbits(32)
        for t in d["send"]:
            s.write(0x10, word(t, payload))
        on = s.write(0x00, 1) + DONE
        play(s, checks, d, on, payload, rng, 0)
        # the same again with another payload. The program waits for the word, and looks for it once in
        # every execution cycle
        payload = rng.getrandbits(32)
        start = len(s.rows)
        for t in d["send"]:
            start = s.write(0x10, word(t, payload)) + DONE
        div = max(1, d["firmware"]["config"]["clkdiv"])
        play(s, checks, d, on + -(-(start - on) // div) * div, payload, rng, 1)
    return s, checks, {}


def sequence(d, rng, rounds, length=100):
    """A file from `draw hear`: in every round `length` pictures in a random order, one right after
    the other, each with a payload and breaks of its own. The host writes and reads while they are
    on the wires. A picture that sends words only comes when they are in the FIFO, and one that gets
    words only when there is a place for them. Also counts how often each picture came."""
    s, checks, counts = Session(), [], {p["name"]: 0 for p in d["pictures"]}
    silent, sending = ([p for p in d["pictures"] if bool(p["send"]) == b] for b in (False, True))
    for _ in range(rounds):
        s.reset()
        load(s, d["firmware"])
        queue = []  # the next pictures that send words: the picture, its payload, and the row from which each of its words is there
        sent = []  # for every word that a picture has taken, the row from which its place is free
        got = []  # for every word that a picture has left: the row from which it is there, the word, and the row from which its place is free

        def host():
            """The next thing that the host does: read a word if there is one, or write one if there
            is a place, or wait for a clock."""
            now = len(s.rows)
            unread = next((g for g in got if g[2] is None and g[0] <= now), None)
            if unread:
                s.read(0x14)
                s.reads[-1] += (unread[1], 0xFFFFFFFF, 0)
                unread[2] = len(s.rows)
            elif sending and sum(len(q[2]) for q in queue) + sum(t > now for t in sent) < 4:
                if all(len(q[2]) == len(q[0]["send"]) for q in queue):
                    queue.append((rng.choice(sending), rng.getrandbits(32), []))
                p, payload, there = next(q for q in queue if len(q[2]) < len(q[0]["send"]))
                there.append(s.write(0x10, word(p["send"][len(there)], payload)) + DONE)
            else:
                s.row()

        for _ in range(rng.randrange(5) if silent else 4):
            host()
        t = s.write(0x00, 1) + DONE
        for _ in range(length):
            while len(s.rows) <= t:
                host()
            ready = silent + [p for p, _, there in queue[:1] if len(there) == len(p["send"]) and there[-1] <= t]
            ready = [p for p in ready if len(p["get"]) + sum(g[2] is None or g[2] > t for g in got) <= 4]
            if not ready:
                break
            p = ready[-1] if ready[-1]["send"] and rng.randrange(2) else rng.choice(ready)
            payload = queue.pop(0)[1] if p["send"] else rng.getrandbits(32)
            rows = columns(p, rng)
            sent += [t + len(rows)] * len(p["send"])
            while len(s.rows) < t + len(rows):
                host()
            put(s, checks, p, t, rows, payload, rng, 0)
            t += len(rows)
            got += [[t, word(w, payload), None] for w in p["get"]]
            counts[p["name"]] += 1
            s.ext = levels(p, rows[-1], payload, rng)
            s.rows[t:] = [(r, (s.ext >> 15) << 3 | u & 7, s.ext & 0xFF) for r, u, _ in s.rows[t:]]
        while any(g[2] is None for g in got):
            host()
        s.idle(20)
    return s, checks, counts


def simulate(path, sim, rounds):
    """For one file: how many pin levels and how many registers were compared, what differs in the
    first and in the second frame, and, if there are several pictures, how often each of them came.
    """
    d = json.loads(path.read_text())
    s, checks, counts = (sequence if "pictures" in d else twice)(d, random.Random(path.stem), rounds)
    return len(checks), len(s.reads), replay(s, checks, sim), counts


def replay(s, checks, sim):
    """Run a session in Icarus Verilog. Returns what differs in the first and in the second frame."""
    with tempfile.TemporaryDirectory() as tmp:
        a, b = pathlib.Path(tmp, "in"), pathlib.Path(tmp, "out")
        a.write_text("".join(f"{r:x} {u:02x} {e:02x}\n" for r, u, e in s.rows))
        subprocess.run(["vvp", "-N", str(sim), f"+in={a}", f"+out={b}"], check=True, capture_output=True)
        out = [l.split() for l in b.read_text().splitlines()]
    bad = [], []

    def pin(row, p):
        """What the chip does with a pin in this row: its level, "off", or "x"."""
        uo, uio, oe = out[row]
        if "x" in uo + uio + oe:
            return "x"
        if p >= 8:
            return int(uo, 16) >> (p - 7) & 1
        return int(uio, 16) >> p & 1 if int(oe, 16) >> p & 1 else "off"

    for frame, row, p, want in checks:
        if pin(row, p) != want:
            bad[frame].append(f"clock {row}: pin {p} is {pin(row, p)}, drawn is {want}")
    for first, addr, want, mask, frame in s.reads:
        got = 0
        for j in range(8, 40):
            got = got << 1 | int(out[first + SCK // 2 + j * SCK][0], 16) & 1
        if got & mask != want & mask:
            bad[frame].append(f"register {addr:#x} is {got:#x}, not {want:#x}")
    return bad


def main():
    """Play all files of the directory and print the differences."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("directory", type=pathlib.Path)
    ap.add_argument("--rounds", type=int, default=20)
    ap.add_argument("--jobs", type=int, default=2)
    a = ap.parse_args()
    files = sorted(a.directory.glob("*.json"))
    with tempfile.TemporaryDirectory() as tmp:
        sim = pathlib.Path(tmp, "replay.vvp")
        top = re.search(r'top_module: *"(\w+)"', (ROOT / "info.yaml").read_text()).group(1)
        subprocess.run(["iverilog", "-g2012", f"-DTOP={top}", "-o", str(sim), str(ROOT / "tools/draw/replay.v"), *map(str, SOURCES)], check=True)
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
            res = list(pool.map(lambda f: simulate(f, sim, a.rounds), files))
    pins = reads = 0
    for f, (n, m, bad, counts) in zip(files, res):
        pins, reads = pins + n, reads + m
        for b, frame in zip(bad, ("first", "second")):
            if b:
                print(f"{f.stem}: {len(b)} differences{'' if counts else f' in the {frame} frame'}, first {b[0]}")
        if counts:
            print(f"{f.stem}: {sum(counts.values()):,} pictures in {a.rounds} sequences, " + ", ".join(f"{k} {n}" for k, n in counts.items()))
    one = [bad for _, _, bad, counts in res if not counts]
    if one:
        first, second = (sum(not bad[i] for bad in one) for i in (0, 1))
        print(f"{first} of {len(one)} programs as drawn, {second} also in a second frame without a reset, {a.rounds} rounds each:")
    print(f"{pins:,} pin levels and {reads:,} registers compared")
    raise SystemExit(any(bad[0] for _, _, bad, _ in res))


if __name__ == "__main__":
    main()
