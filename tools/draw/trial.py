#!/usr/bin/env python3
"""How often can `draw` handle a randomly chosen protocol?

    trial.py <randomness> <count> <directory>

<randomness> is the hex string of a round of a public random beacon. Every choice comes from its
SHA-256, so everybody gets the same pictures. TRIAL.md has the rules, and this file is their exact
form. The directory gets one picture for each protocol, for `draw prove`.
"""
import hashlib
import pathlib
import sys


class Stream:
    """Random numbers from SHA-256(randomness / case / counter)."""

    def __init__(self, seed: str, case: int):
        self.seed, self.case, self.n, self.buf = seed, case, 0, b""

    def below(self, k: int) -> int:
        """A number from 0 to k - 1, all of them equally likely."""
        while True:
            if len(self.buf) < 4:
                self.buf += hashlib.sha256(f"{self.seed}/{self.case}/{self.n}".encode()).digest()
                self.n += 1
            v, self.buf = int.from_bytes(self.buf[:4], "big"), self.buf[4:]
            if v < 2**32 - 2**32 % k:
                return v % k

    def pick(self, items):
        """One of these items."""
        return items[self.below(len(items))]

    def range(self, a: int, b: int) -> int:
        """A number from a to b, both included."""
        return a + self.below(b - a + 1)


LEVEL = "_-"
LETTERS = "abcdefghijklmnopqrstuvwxyz012345"


def flip(cells: str) -> str:
    """The same cells with every level inverted."""
    return cells.translate(str.maketrans("_-", "-_")).swapcase()


def letters(r: Stream, first: int, n: int) -> str:
    """The payload bits in the order in which they are sent."""
    s = LETTERS[first : first + n]
    return s if r.below(2) else s[::-1]


def words(n: int, alphabet: str):
    """All words with `n` characters of this alphabet."""
    return [""] if n == 0 else [w + c for w in words(n - 1, alphabet) for c in alphabet]


def wire(r: Stream):
    """One line without a clock: at rest, a start mark, a code word for each bit, perhaps a mark
    between groups, a stop mark, at rest."""
    sends = r.below(2) == 0
    idle = r.below(2)
    bits = letters(r, 0, r.range(4, 16))
    code = r.pick([w for w in words(r.range(1, 4), "_-aA") if "a" in w.lower()])
    start = LEVEL[1 - idle] + r.pick(words(r.range(0, 3), "_-"))
    stop = r.pick(words(r.range(0, 3), "_-"))
    group, mark = (r.range(2, 8), r.pick(words(r.range(1, 2), "_-"))) if r.below(3) == 0 else (0, "")
    body = ""
    for i, b in enumerate(bits):
        if group and i and i % group == 0:
            body += mark
        body += code.replace("a", "\0").replace("A", b.upper()).replace("\0", b)
    if sends:
        return r.range(2, 8), [("out", 1, "line", LEVEL[idle] + start + body + stop + LEVEL[idle] * 3)]
    # a listener can only count on the level in the middle half of each cell, and the frame may come at
    # any time
    eye = "".join("?" + c * 2 + "?" for c in start[1:] + body + stop)
    return r.range(1, 3), [("in", 2, "line", LEVEL[idle] + ":" + LEVEL[1 - idle] * 3 + "?" + eye + LEVEL[idle] * 8)]


def clocked(r: Stream):
    """A clock, one or two data lines in one or both directions, and perhaps a select line."""
    drives = r.below(2) == 0
    rest = r.below(2)
    early = r.below(2) == 0  # is the data there before the first edge of the clock, or does it change with it?
    n = r.range(4, 16)
    k = r.pick([1, 1, 2])  # data lines for each direction
    way = r.below(3)  # out, in, both
    select = r.below(3)  # none, active low, active high
    lead, lag, dummy = r.range(1, 3), r.range(1, 3), r.below(3)
    if way == 2:
        n = min(n, 16 // k)  # 32 letters
    out = [letters(r, 0, n)] if way != 1 else []
    inn = [letters(r, n if way == 2 else 0, n)] if way != 0 else []
    if k == 2:  # two bits for each clock pulse
        n = max(2, n // 2)
        out, inn = ([w[0 : 2 * n : 2], w[1 : 2 * n : 2]] for w in (out + inn)[:1] * 2) if way != 2 else (
            [out[0][0 : 2 * n : 2], out[0][1 : 2 * n : 2]], [inn[0][0 : 2 * n : 2], inn[0][1 : 2 * n : 2]])
        if way == 0:
            inn = []
        if way == 1:
            out = []
    a, b = LEVEL[rest], LEVEL[1 - rest]
    phases = a * (lead + 2) + (b + a) * (dummy + n) + a * (lag + 3)
    first = lead + 2 + 2 * dummy - (1 if early else 0)  # the phase in which the first bit begins
    active = (2, lead + 2 + 2 * (dummy + n) + lag)  # the phases with select
    # a phase that comes from outside may last longer, and the chip has one cell to react to an edge
    phase = (lambda c: c) if drives else (lambda c: c * 2 + ":")
    answer = (lambda c, new: c) if drives else (lambda c, new: ("?" if new else c) + c + ":")

    def data(s, gap):
        """A line whose level is known in the two phases of each bit, with `gap` everywhere else."""
        return [s[(i - first) // 2] if first <= i < first + 2 * n else gap for i in range(len(phases))]

    lines = []
    if select:
        on = LEVEL[select - 1]
        lines.append(("sel", 4, "".join(phase(on if active[0] <= i < active[1] else flip(on)) for i in range(len(phases))), drives))
    lines.append(("clk", 7, "".join(phase(c) for c in phases), drives))
    for i, w in enumerate(out):
        cells = data(w, "?")
        lines.append((f"dout{i}", 5 + i, "".join(answer(c, j == 0 or c != cells[j - 1]) for j, c in enumerate(cells)), True))
    for i, w in enumerate(inn):
        lines.append((f"din{i}", 2 + i, "".join(phase(c) for c in data(w, "?" if drives else "-")), False))
    return r.range(2, 8) if drives else r.range(4, 8), [("out" if o else "in", p, name, c) for name, p, c, o in lines]


def shared(r: Stream):
    """A clock and one data line for both directions. The chip sends, lets go for some pulses, and
    reads the answer."""
    rest = r.below(2)
    late = r.below(2)  # in which of the two phases of a pulse the bit appears on the line
    asks, turn, answers = r.range(2, 12), r.range(1, 2), r.range(2, 12)
    select = r.below(3)
    lead, lag = r.range(1, 3), r.range(1, 3)
    n = asks + turn + answers
    a, b = LEVEL[rest], LEVEL[1 - rest]
    first = lead + 2 + late
    clock = a * (lead + 2) + (b + a) * n + a * (lag + 3)
    out, inn = letters(r, 0, asks), letters(r, asks, answers)
    chip = "." * 2 + "?" * (first - 2) + "".join(c * 2 for c in out)
    dev = "-" * len(chip) + "?" * (2 * turn) + "".join("?" + c for c in inn)
    lines = [("out", 7, "clk", clock), ("out", 5, "dio", chip.ljust(len(clock), ".")), ("in", 5, "dev", (dev + "?").ljust(len(clock), "-"))]
    if select:
        on = LEVEL[select - 1]
        # next to the clock, so that side-set can drive both
        lines.insert(0, ("out", 6, "sel", flip(on) * 2 + on * (lead + 2 * n + lag) + flip(on) * 3))
    return r.range(2, 8), lines


def slots(r: Stream):
    """One open-drain line, which everybody can only pull low. The chip begins every slot. It writes
    some bits, and reads some that a device answers."""
    start, body, rest = r.range(1, 2), r.range(2, 4), r.range(1, 2)
    writes, reads = r.range(0, 8), r.range(0, 8)
    if writes + reads == 0:
        writes = 8
    bits = letters(r, 0, writes) + letters(r, writes, reads)
    chip, wire_ = "-" * 2, "-" * 2
    for i, b in enumerate(bits):
        chip += "_" * start + (b if i < writes else "-") * body + "-" * rest
        wire_ += "-" * (start + body + rest) if i < writes else "-" * start + "?" + b * (body - 1) + "?" * rest
    res = [("pull", 2, "line", chip + "-" * 2)]
    if reads:
        res.append(("in", 2, "dev", wire_ + "-" * 2))
    return r.range(2, 8), res


def parallel(r: Stream):
    """Two to four data lines at once, written or read, and a strobe line that says when."""
    k, rounds = r.range(2, 4), r.range(1, 4)
    rest = r.below(2)
    writes = r.below(2) == 0
    before, active, after = r.range(1, 2), r.range(1, 2), r.range(1, 2)
    strobe, lines = LEVEL[rest] * 2, ["?" * 2 for _ in range(k)]
    for i in range(rounds):
        strobe += LEVEL[rest] * before + LEVEL[1 - rest] * active + LEVEL[rest] * after
        for j in range(k):
            bit = LETTERS[i * k + j]
            # what we write is there before, during and after the strobe, and what we read is there in the
            # last cell of the strobe
            lines[j] += bit * (before + active + after) if writes else "?" * (before + active - 1) + bit + "?" * after
    res = [("out" if writes else "in", 1 + j, f"d{j}", c + "??") for j, c in enumerate(lines)]
    return r.range(2, 8), [("out", 0, "stb", strobe + LEVEL[rest] * 2)] + res


def main():
    """Write the pictures."""
    seed, count, out = sys.argv[1].lower(), int(sys.argv[2]), pathlib.Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    for i in range(1, count + 1):
        r = Stream(seed, i)
        family = r.pick([wire, wire, clocked, clocked, shared, slots, parallel])
        cell, lines = family(r)
        text = f"# protocol {i} of {count}, family {family.__name__}, drawn from {seed}\ncell {cell}\n"
        text += "".join(f"{kind:<4} {pin} {name:<4} {cells}\n" for kind, pin, name, cells in lines)
        (out / f"p{i:03}.txt").write_text(text)


if __name__ == "__main__":
    main()
