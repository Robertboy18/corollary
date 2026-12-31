#!/usr/bin/env python3
"""Convert a WaveDrom timing diagram to a drawing for program search and proof.

    wavedrom.py prove DIAGRAM.json OUT [--cell 16]     a diagram of your own: the picture, and what `draw prove` makes of it
    wavedrom.py fetch DIR                              the 60 diagrams of sample.tsv from GitHub, by hash (`gh api`, read only)
    wavedrom.py sample DIR OUT [--jobs 2]              these 60, judged as in judge.py, and results.tsv. Each call of the tool and of Lean has 900 seconds

The chip plays every line of the diagram. A period of WaveDrom is two cells if the diagram has a
clock or a shift by half a period, and one cell otherwise. `p` is high and then low, `n` low and
then high, `0 l d` low, `1 h` high. With `z u` nobody drives the line, with `x` the level doesn't
matter, `.` and `|` mean the same as before, and `=` and `2` to `9` are one bit that the host
chooses. The same label on the same line is the same bit. So of a bus that is drawn as one line we
play one wire. A diagram with more than 15 lines, 32 bits or 8 lines that let go is too big: the
chip can drive 15 pins and let go of 8 of them, and the planner has the host send one word for each
picture.

WaveDrom doesn't say which line is on which pin, and the planner of `draw` is particular about that.
So there are three ways to write the picture, and the first one with a program counts:
1. the lines as they come, those that let go first
2. the lines with bits next to each other, up to four of the others below them and the rest above,
   and a column at rest in front if a line shows a bit in the first one
3. as 2, but if a line with bits has a constant level after them, the host sends that level too, and
   where the level doesn't matter, it is that of the bit next to it.
"""
import argparse
import base64
import concurrent.futures
import csv
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import judge  # noqa: E402

KEYS = ["number", "lines", "cells", "bits", "way", "verdict", "words", "covers", "seconds", "reason", "repository", "path", "blob"]
TOKEN = re.compile(r"""(?:\s|\ufeff|//[^\n]*|/\*.*?\*/)*(?:(?P<text>"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|`(?:\\.|[^`\\])*`)|(?P<mark>[{}\[\]:,+])|(?P<word>[^\s{}\[\]:,"'`+]+)|(?P<end>\Z))""", re.S)
LEVEL = {**dict.fromkeys("0lLdD", "_"), **dict.fromkeys("1hH", "-"), **dict.fromkeys("xX", "?"), **dict.fromkeys("zZuU", ".")}


class Refused(Exception):
    """We can't make a picture of this diagram, for the reason in the message."""
    pass


def parse(text):
    """JSON as WaveDrom's editor takes it: keys without quotes, any kind of quotes, comments, spare
    commas, and strings joined with +."""
    tokens, at = [], 0
    while not tokens or tokens[-1][0] != "end":
        m = TOKEN.match(text, at)
        if not m:
            raise Refused(f"can't read it from {text[at:at + 12]!r} on")
        tokens.append((m.lastgroup, m[m.lastgroup]))
        at = m.end()
    tokens.reverse()

    def plain(kind, t):
        """A string without its quotes and backslashes, or the word as it is."""
        return re.sub(r"\\(.)", r"\1", t[1:-1], flags=re.S) if kind == "text" else t

    def value():
        """The next value."""
        kind, t = tokens.pop()
        if kind == "mark" and t in "{[":
            out, close = {} if t == "{" else [], ("mark", "}" if t == "{" else "]")
            while tokens[-1] != close:
                if tokens[-1] == ("mark", ","):
                    tokens.pop()
                elif t == "[":
                    out.append(value())
                else:
                    key = plain(*tokens.pop())
                    if tokens.pop() != ("mark", ":"):
                        raise Refused("a key without a colon")
                    out[key] = value()
            tokens.pop()
            return out
        if kind == "text":
            s = plain(kind, t)
            while tokens[-1] == ("mark", "+"):
                tokens.pop()
                s += str(value())
            return s
        if kind != "word":
            raise Refused(f"{t or 'the end'} where a value should be")
        return int(t) if re.fullmatch(r"-?\d+", t) else float(t) if re.fullmatch(r"-?\d*\.\d+", t) else t
    return value()


def waves(signal):
    """The lines of a signal list, also those inside of groups."""
    for x in signal:
        if isinstance(x, list):
            yield from waves(x)
        elif isinstance(x, dict) and isinstance(x.get("wave"), str) and x["wave"].strip():
            yield x


def number(x, default):
    """A number, or `default` if it isn't one."""
    return float(x) if isinstance(x, (int, float)) or isinstance(x, str) and re.fullmatch(r"-?\d*\.?\d+", x) else default


def read(text):
    """The lines of the diagram as [(name, cells)], all with the same length. A cell is `-`, `_`,
    `?`, `.` or the number of a bit."""
    diagram = parse(text)
    if not isinstance(diagram, dict) or not isinstance(diagram.get("signal"), list):
        raise Refused("no signal list")
    lines = list(waves(diagram["signal"]))
    if len(lines) < 2:
        raise Refused("fewer than two waves")
    half = any(re.search("[pPnN]", w["wave"]) or abs(number(w.get("phase"), 0)) % 1 >= 0.25 for w in lines)
    rows, bits = [], {}
    for k, w in enumerate(lines):
        wide, shift = (round((1 + half) * number(w.get(key), default)) for key, default in (("period", 1), ("phase", 0)))
        wide = max(1, wide)
        labels = w.get("data", [])
        labels = labels.split() if isinstance(labels, str) else labels if isinstance(labels, list) else []
        cells, now, clock, seen = [], "?", None, 0
        for c in re.sub(r"\s", "", w["wave"]):
            if c not in ".|":
                clock = {"p": "-_", "n": "_-"}.get(c.lower())
            if clock:
                now = clock[1]
                cells += clock[0] * (wide - wide // 2) + clock[1] * (wide // 2)
                continue
            if c in LEVEL:
                now = LEVEL[c]
            elif c in "=23456789":
                now = bits.setdefault((k, str(labels[seen]) if seen < len(labels) else f"#{seen}"), len(bits))
                seen += 1
            elif c not in ".|":
                raise Refused(f"a wave with the character {c}")
            cells += [now] * wide
        cells = cells[shift:] if shift > 0 else cells[:1] * -shift + cells
        if not cells:
            raise Refused("a wave that is shifted away")
        rows.append((re.sub(r"\W+", "_", str(w.get("name", "")), flags=re.A)[:14].strip("_").lower() or f"line{k}", cells))
    if len(bits) > 32:
        raise Refused(f"more than 32 bits ({len(bits):,})")
    if len(rows) > 15:
        raise Refused(f"more than 15 lines ({len(rows)})")
    if sum("." in c for _, c in rows) > 8:
        raise Refused("more than 8 lines that let go")
    long = max(len(c) for _, c in rows)
    return [(n, c + c[-1:] * (long - len(c))) for n, c in rows]


def bit(c):
    """Whether a cell is the number of a bit."""
    return isinstance(c, int)


def arrange(rows, way):
    """The lines in the order of their pins, and remarks for the picture file."""
    lets_go = [r for r in rows if "." in r[1]]
    if way == 1:
        return lets_go + [r for r in rows if "." not in r[1]], []
    if any(bit(c[0]) for _, c in rows):
        rows = [(n, ["_" if bit(c[0]) else c[0], *c]) for n, c in rows]
        lets_go = [r for r in rows if "." in r[1]]
    data = [r for r in rows if any(map(bit, r[1]))]
    rest = sorted((r for r in rows if r not in data and r not in lets_go), key=lambda r: -sum(a != b and "?" not in (a, b) for a, b in zip(r[1], r[1][1:])))
    middle = [r for r in lets_go if r not in data] + [r for r in lets_go if r in data] + [r for r in data if r not in lets_go]
    if way == 2:
        return rest[:4] + middle + rest[4:], []
    new, sent = max((c for _, r in data for c in r if bit(c)), default=-1) + 1, {"_": [], "-": []}
    begin = min((k for _, r in data for k, c in enumerate(r) if bit(c)), default=0)
    for i, (n, r) in enumerate(middle):
        if not any(map(bit, r)):
            continue
        r, level = list(r), None
        for k in range(begin, len(r)):
            if r[k] in ("_", "-"):
                if level != r[k]:
                    level = r[k]
                    sent[level].append(new)
                    new += 1
                r[k] = sent[level][-1]
            elif bit(r[k]):
                level = None
            elif r[k] == "?":
                near = [c for c in (r[k - 1:k] if k > begin else []) + r[k:] if bit(c)]
                r[k] = near[0] if near else r[k]
            else:
                raise Refused("a line with bits lets go")
        middle[i] = n, r
    if new > 32:
        raise Refused(f"more than 32 bits with the constant levels ({new})")
    names = {level: " ".join(judge.LETTERS[b] for b in found) for level, found in sent.items()}
    return rest[:4] + middle + rest[4:], [f"# these letters are constant in the diagram, and the host has to send them: {names['_'] or 'none'} (low), {names['-'] or 'none'} (high)"]


def picture(name, rows, way, cell):
    """The text of the picture file."""
    rows, remarks = arrange(rows, way)
    lines = [f"out {q} {n} " + "".join(judge.LETTERS[c] if bit(c) else c for c in cells) for q, (n, cells) in enumerate(rows)]
    return "\n".join([f"# {name}", *remarks, f"cell {cell}", *lines, ""])


def ways(name, rows, out, cell):
    """The picture files, one after the other: (way, file, reason if there is none). If two ways
    give the same picture it counts once."""
    done = set()
    for way in (1, 2, 3):
        try:
            text = picture(name, rows, way, cell)
        except Refused as e:
            yield way, None, str(e)
            continue
        if text not in done:
            done.add(text)
            f = out / f"{name}_{way}.txt"
            f.write_text(text)
            yield way, f, ""


def prove(a):
    """`wavedrom.py prove`"""
    a.out.mkdir(parents=True, exist_ok=True)
    name = re.sub(r"\W+", "_", a.diagram.stem, flags=re.A)
    for way, f, why in ways(name, read(a.diagram.read_text()), a.out, a.cell):
        code, text = (1, f"no program: {why}\n") if f is None else judge.call([str(judge.LEAN / ".lake/build/bin/draw"), "prove", str(f.resolve()), "-o", str(a.out.resolve())], a.limit)
        if code == 0:
            print(f"way {way}, {f}:\n{text}\nLean checks the theorem with (cd lean && lake env lean {a.out.resolve() / f.stem}.lean)")
            return 0
        print(f"way {way}:", (re.findall(r"no program: .*", text) or [text.strip()])[-1])
    return 1


def fetch(a):
    """`wavedrom.py fetch`"""
    a.out.mkdir(parents=True, exist_ok=True)
    for r in csv.DictReader(open(HERE / "sample.tsv"), delimiter="\t"):
        f = a.out / f"wd{r['outcome']}.json"
        if r["outcome"].isdigit() and not f.exists():
            p = subprocess.run(["gh", "api", f"repos/{r['repository']}/git/blobs/{r['blob']}", "--jq", ".content"], capture_output=True, text=True)
            f.write_bytes(base64.b64decode(p.stdout)) if p.returncode == 0 else print("not there any more:", r["repository"], r["path"])


def sample(a):
    """`wavedrom.py sample`"""
    a.out.mkdir(parents=True, exist_ok=True)

    def one(r):
        """The row of the table for one diagram."""
        row = dict.fromkeys(KEYS, "") | {k: r[k] for k in ("repository", "path", "blob")} | {"number": r["outcome"], "verdict": "too big"}
        try:
            rows = read((a.diagrams / f"wd{r['outcome']}.json").read_text())
        except Refused as e:
            return row | {"reason": str(e)}
        row |= {"lines": len(rows), "cells": len(rows[0][1]), "bits": len({(n, c) for n, cells in rows for c in cells if bit(c)}), "verdict": "refused"}
        for way, f, why in ways(f"wd{r['outcome']}", rows, a.out, 16):
            row["reason"] = row["reason"] or why
            if f:
                got = judge.judge(f.resolve(), a.out.resolve(), a.limit)
                row |= {k: got[k] for k in ("verdict", "words", "covers", "seconds", "reason")} | {"way": way}
                if row["verdict"] == "pass":
                    break
        return row
    diagrams = [r for r in csv.DictReader(open(HERE / "sample.tsv"), delimiter="\t") if r["outcome"].isdigit()]
    rows = []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for row in pool.map(one, diagrams):
            rows.append(row)
            print("\t".join(str(row[k]) for k in KEYS[:10]), flush=True)
    (a.out / "results.tsv").write_text("\n".join("\t".join(str(r[k]) for k in KEYS) for r in [dict(zip(KEYS, KEYS)), *rows]) + "\n")
    for v in ("pass", "refused", "failed", "too big"):
        print(f"{v}: {sum(r['verdict'] == v for r in rows)} of {len(rows)}")
    return int(any(r["verdict"] == "failed" for r in rows))


def main():
    """Read the command line."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(required=True)
    p = sub.add_parser("prove")
    p.add_argument("diagram", type=pathlib.Path)
    p.add_argument("--cell", type=int, default=16, help="clocks for a cell")
    p.set_defaults(run=prove)
    q = sub.add_parser("fetch")
    q.set_defaults(run=fetch)
    s = sub.add_parser("sample")
    s.add_argument("diagrams", type=pathlib.Path)
    s.add_argument("--jobs", type=int, default=2)
    s.set_defaults(run=sample)
    for x in (p, q, s):
        x.add_argument("out", type=pathlib.Path)
        x.add_argument("--limit", type=int, default=900, help="seconds for each call of the tool and of Lean")
    a = ap.parse_args()
    try:
        return a.run(a)
    except Refused as e:
        return f"no picture: {e}"


if __name__ == "__main__":
    sys.exit(main())
