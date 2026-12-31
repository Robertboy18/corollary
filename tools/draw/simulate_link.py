#!/usr/bin/env python3
"""Simulate two connected chips in Icarus Verilog, each with its own clock.

    simulate_link.py <directory> [--rounds N] [--jobs N] [--seed N] [--out TABLE]

This doesn't use Lean. It reads the JSON files that `draw link` writes, with the program for each
end and with how far apart the two clocks may be in the theorem `arrives_apart`. A file without this
number is left out, and it's an error if none is left. In every round both hosts load their program
through the SPI pins of their chip. The listener is switched on, then after some time the sender,
and when the picture is over the listener's host reads its words over SPI. The payload, the time in
between and the phase of the clocks are random.

First the clocks are as far apart as the theorem allows: with a slower sender, with a faster one,
and with a speed that jumps between the two on the way. No word may be wrong there, or the script
ends with an error. Then the clocks go farther apart until a word is wrong, and the table says where
that was. This is a test and not a proof.
"""
import argparse
import concurrent.futures
import itertools
import json
import pathlib
import random
import re
import subprocess
import tempfile

from simulate import DONE, ROOT, SCK, SOURCES, Session, load, word

UNIT = 20  # half a clock of the sender in ps, divided by 1000
CLOCK = 2000 * UNIT


def changing(low, high, rng):
    """A speed for each clock. It stays the same for a while, and it's often at one of the two ends."""
    while True:
        yield from [rng.choice([low, high, rng.randint(low, high)])] * rng.randrange(1, 200)


class Chip(Session):
    """A session with a clock of its own. For each of its clocks, `speeds` says how many thousandths
    of a clock pass at the sender in the meantime."""

    def __init__(self, speeds):
        self.speeds, self.halves, self.now = speeds, [], 0
        super().__init__()

    def row(self, *args, **kw):
        """One clock, as in `Session`, and how long it takes."""
        super().row(*args, **kw)
        self.halves.append(UNIT * next(self.speeds))
        self.now += 2 * self.halves[-1]

    def until(self, time):
        """Do nothing until this time."""
        while self.now < time:
            self.row()


def session(link, rng, rounds, speeds):
    """The input pins of both chips, and what every register that the listener's host reads has to
    be."""
    a, b = Chip(itertools.repeat(1000)), Chip(speeds)
    phase = rng.randrange(CLOCK)
    b.halves[0] += phase
    b.now += 2 * phase
    send, get = link["sender"]["send"], link["listener"]["get"]
    clocks = sum(l != ":" for l in link["sender"]["lines"][0]["cells"]) * link["sender"]["cell"] + link["sender"]["lead"]
    for _ in range(rounds):
        payload = rng.getrandbits(32)
        a.until(b.now)
        b.until(a.now)
        for s, end in (a, "sender"), (b, "listener"):
            s.reset()
            load(s, link[end]["firmware"])
        for t in send:
            a.write(0x10, word(t, payload))
        b.write(0x00, 1)
        a.until(b.now + (rng.randrange(100) - DONE) * CLOCK)
        a.write(0x00, 1)
        b.until(a.now + clocks * CLOCK)
        b.read(0x03)
        b.reads[-1] += (len(get) << 4, 0xF0)
        for t in get:
            b.read(0x14)
            b.reads[-1] += (word(t, payload), 0xFFFFFFFF)
    a.until(b.now)
    return a, b


def wrong(link, sim, rounds, speed, seed):
    """In how many rounds the listener's host reads something wrong."""
    rng = random.Random(seed)
    a, b = session(link, rng, rounds, itertools.repeat(speed) if isinstance(speed, int) else changing(*speed, rng))
    rest = sum((l["cells"][0] != "_") << l["pin"] for l in link["sender"]["lines"]) | 0xFF & ~sum(1 << l["pin"] for l in link["sender"]["lines"])
    with tempfile.TemporaryDirectory() as tmp:
        files = [pathlib.Path(tmp, n) for n in ("a", "b", "out")]
        for s, f in zip((a, b), files):
            f.write_text("".join(f"{r:x} {u:02x} {h}\n" for (r, u, _), h in zip(s.rows, s.halves)))
        subprocess.run(["vvp", "-N", str(sim), *(f"+{f.name}={f}" for f in files), f"+rest={rest:x}"], check=True, capture_output=True)
        out = [int(l, 16) & 1 if "x" not in l else 2 for l in files[2].read_text().split()]
    each = 1 + len(link["listener"]["get"])
    bad = []
    for first, _, want, mask in b.reads:
        got = [out[first + SCK // 2 + j * SCK] for j in range(8, 40)]
        bad.append(2 in got or int("".join(map(str, got)), 2) & mask != want & mask)
    return sum(any(bad[i:i + each]) for i in range(0, len(bad), each))


def judge(name, link, sim, rounds, seed):
    """The rounds with something wrong inside the range of the theorem, and the smallest difference
    outside of it with something wrong, for a slower and for a faster sender."""
    e = link["apart"]
    inside = [wrong(link, sim, rounds, s, f"{seed} {name} {s}") for s in (1000 - e, 1000 + e, (1000 - e, 1000 + e))]
    outside = []
    for sign in (-1, 1):
        good, bad = e, None
        while bad is None or good + 1 < bad:
            d = good + max(8, good // 4) if bad is None else (good + bad) // 2
            if d > 500:
                break
            if wrong(link, sim, rounds, 1000 + sign * d, f"{seed} {name} {sign * d}"):
                bad = d
            else:
                good = d
        outside.append(bad)
    return inside, outside


def main():
    """Play all pairs of the directory and print the table."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("directory", type=pathlib.Path)
    ap.add_argument("--rounds", type=int, default=20)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", type=pathlib.Path)
    a = ap.parse_args()
    links = {f.stem.removesuffix("_link"): json.loads(f.read_text()) for f in sorted(a.directory.glob("*_link.json"))}
    links = {n: link for n, link in links.items() if link["apart"]}
    if not links:
        raise SystemExit(f"no pair with a theorem for two clocks in {a.directory}")
    with tempfile.TemporaryDirectory() as tmp:
        sim = pathlib.Path(tmp, "pair.vvp")
        top = re.search(r'top_module: *"(\w+)"', (ROOT / "info.yaml").read_text()).group(1)
        subprocess.run(["iverilog", "-g2012", f"-DTOP={top}", "-o", str(sim), str(ROOT / "tools/draw/pair.v"), *map(str, SOURCES)], check=True)
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
            res = list(pool.map(lambda n: judge(n, links[n], sim, a.rounds, a.seed), links))
    percent = lambda d: "" if d is None else f"{d / 10:g} %"
    table = ["name\ttheorem\trounds\twrong_slower\twrong_faster\twrong_changing\tfirst_wrong_slower\tfirst_wrong_faster"]
    for (name, link), (inside, outside) in zip(links.items(), res):
        table.append("\t".join([name, percent(link["apart"]), str(a.rounds), *map(str, inside), *map(percent, outside)]))
    text = "\n".join(table) + "\n"
    print(text, end="")
    if a.out:
        a.out.write_text(text)
    bad = sum(sum(inside) for inside, _ in res)
    print(f"{len(links)} drawings, {3 * a.rounds * len(links):,} rounds in the range of the theorem, {bad} of them wrong")
    raise SystemExit(bad > 0)


if __name__ == "__main__":
    main()
