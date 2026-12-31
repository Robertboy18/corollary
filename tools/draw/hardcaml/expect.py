#!/usr/bin/env python3
"""Replay Hardcaml test waveforms on the RTL and print the pins in Hardcaml format.

    expect.py play <file> ... [--out WORDS.json]     every picture in these files; with --out also the program and the words for the host
    expect.py fetch <directory>                      the files of public.tsv: all with a waveform in Jane Street's public repositories; <directory> must not exist yet
    expect.py public <directory>                     play all of them, and write public_results.tsv

We can play a picture if it has one to eight signals of one bit besides its clocks, each of them 0
or 1 all the time and printed large enough to see every edge. These pictures go through one program,
one after the other: `player8` in ../replay/player.json, which sends eight pins from the FIFO, one
step every 88 clocks. A step is one clock of the test, or a part of it if a signal changes in the
middle of a clock.

`pack` in ../replay/replay.py makes the words for the host. Lean proves for all words that the pins
of the Verilog show them (`Player.every_waveform_eight` in lean/Wave/Player.lean), and this run
looks at every clock too. Then we print the levels of the pins with Hardcaml's characters, and that
has to be the text in the file, in the two rows of each signal that was played. Clocks, buses and
notes are left out. The width of a clock, the end of a row and the level in front of the first clock
come from the picture.

Icarus Verilog is `iverilog` and `vvp`, in the directory IVERILOG if that is set.
"""
import argparse
import collections
import csv
import hashlib
import json
import pathlib
import sys
import urllib.parse
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "replay")]
import drawings                                                          # noqa: E402
import replay                                                            # noqa: E402

PLAYER = replay.PROGRAMS["player8"]


def printed(cells, width, before):
    """The two rows of a signal as Hardcaml prints them, with `width` characters for each cell.
    `before` is the level in front of the first one."""
    top = bottom = ""
    for cell in cells:
        edge = cell != before
        top += ("┌" if edge else "─") + "─" * (width - 1) if cell == "-" else ("┐" if edge else " ") + " " * (width - 1)
        bottom += ("┘" if edge else " ") + " " * (width - 1) if cell == "-" else ("└" if edge else "─") + "─" * (width - 1)
        before = cell
    return top, bottom


def why_not(lines, small):
    """Why we can't play a picture, or "" if we can."""
    if small:
        return "printed too small to see every edge"
    if not lines:
        return "no signal of one bit besides its clocks"
    if len(lines) > 8:
        return "more than eight signals of one bit"
    if set("".join(line for _, line in lines)) - set("-_"):
        return "a signal with X or Z"
    return ""


def pictures(texts):
    """All pictures in these (name, text) pairs, and the levels of the eight pins for those that we
    can play, one picture after the other. Each picture knows where it begins."""
    found, levels = [], [[] for _ in range(8)]
    for name, text in texts:
        for number, rows in enumerate(drawings.frames(text), 1):
            lines, width, _, small = drawings.grid(rows)
            reason = why_not(lines, small)
            steps = 0 if reason else -(-max(len(line) for _, line in lines) // width)
            found.append({"file": name, "picture": number, "signals": len(lines), "steps": steps, "reason": reason, "rows": rows, "lines": lines, "width": width, "begin": len(levels[0])})
            for q in range(8 if steps else 0):                           # a pin is high if it has no signal or its signal is over
                cells = lines[q][1][::width] if q < len(lines) else ""
                levels[q] += [int(c == "-") for c in cells.ljust(steps, "-")]
    return found, levels


def play(texts, out=None):
    """Play these files. Returns the pictures with a verdict for each, and whether everything came
    out right."""
    found, levels = pictures(texts)
    if not levels[0]:
        return found, True
    words, _ = replay.pack(levels)
    if out:
        out.write_text(json.dumps({"image": PLAYER["image"], "word every": PLAYER["word every"], "words": words}, indent=1) + "\n")
    queued, there, first = replay.pace(PLAYER, len(words))
    pins, step = replay.simulate(PLAYER, words, queued, there), PLAYER["step"]
    wrong, clocks = replay.compare(PLAYER, levels, pins, first)
    for p in (p for p in found if not p["reason"]):
        text, same = [wave for _, wave in p["rows"]], 0
        for q, (name, line) in enumerate(p["lines"]):
            seen = ["-" if pins[first + step * (p["begin"] + s) + step // 2][q] else "_" for s in range(-(-len(line) // p["width"]))]
            at = next(i for i, (n, _) in enumerate(p["rows"][:-1]) if n == name and drawings.levels(text[i], text[i + 1]) == line)
            before = "_" if text[at][0] == "┌" and text[at + 1][0] == "┘" else "-" if text[at][0] == "┐" else line[0]      # there can be an edge at the very start
            same += all(new[:len(line)] == old[:len(line)] and not old[len(line):].strip() for new, old in zip(printed(seen, p["width"], before), text[at:at + 2]))
        p["same"] = same
    print(f"{sum(p['signals'] for p in found if not p['reason'])} signals in {len(levels[0]):,} steps; {wrong} of {clocks:,} clocks differ on the pins")
    return found, not wrong and all(p["reason"] or p["same"] == p["signals"] for p in found)


def verdict(p):
    """The outcome of one picture in words."""
    return f"not played: {p['reason']}" if p["reason"] else "the same text" if p["same"] == p["signals"] else f"{p['same']} of {p['signals']} signals are the same text"


def own(a):
    """`expect.py play`: any files."""
    found, right = play([(str(f), f.read_text(encoding="utf-8")) for f in a.files], a.out)
    for p in found:
        print(f"{p['file']}, picture {p['picture']}, {p['signals']} signals: {verdict(p)}")
    return not right


def table():
    """The rows of public.tsv: repository, commit, path and checksum of each file."""
    return list(csv.DictReader(open(HERE / "public.tsv", encoding="utf-8"), delimiter="\t"))


def fetch(a):
    """`expect.py fetch`: download the files of public.tsv."""
    a.directory.mkdir(parents=True)
    for i, r in enumerate(table(), 1):
        with urllib.request.urlopen(f"https://raw.githubusercontent.com/{r['repository']}/{r['commit']}/{urllib.parse.quote(r['path'])}", timeout=60) as answer:
            (a.directory / f"{i:02}").write_bytes(answer.read())
    print(f"{i} files")


def public(a):
    """`expect.py public`: check that these are the files of public.tsv, play them, and write
    public_results.tsv."""
    texts = []
    for i, r in enumerate(table(), 1):
        text = (a.directory / f"{i:02}").read_bytes()
        if hashlib.sha256(text).hexdigest() != r["sha256"]:
            sys.exit(f"{a.directory / f'{i:02}'} isn't {r['path']} in {r['repository']} at {r['commit']}")
        texts.append(((r["repository"], r["path"]), text.decode()))
    found, right = play(texts)
    (HERE / "public_results.tsv").write_text("repository\tpath\tpicture\tsignals\tsteps\tverdict\n" + "".join(
        "\t".join([*p["file"], str(p["picture"]), str(p["signals"]), str(p["steps"]), verdict(p)]) + "\n" for p in found), encoding="utf-8")
    for v, n in collections.Counter(map(verdict, found)).most_common():
        print(f"{n:4} of {len(found)} pictures: {v}")
    return not right


def main():
    """Read the command line."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(required=True)
    s = sub.add_parser("play")
    s.add_argument("files", type=pathlib.Path, nargs="+")
    s.add_argument("--out", type=pathlib.Path)
    s.set_defaults(run=own)
    for name, run in (("fetch", fetch), ("public", public)):
        s = sub.add_parser(name)
        s.add_argument("directory", type=pathlib.Path)
        s.set_defaults(run=run)
    a = ap.parse_args()
    return a.run(a)


if __name__ == "__main__":
    sys.exit(main())
