#!/usr/bin/env python3
"""Run every scenario with the layout’s cell and wire delays.

    delays.py <netlist.v> <directory of pdk.sh> <delays.sdf> slow|fast [--work DIR] [--parts N] [--out FILE.tsv]
    delays.py <netlist.v> <directory of pdk.sh> none zero ...            the same without delays, a few minutes

The other tests treat a gate as if it answered at once. On the chip every cell and every wire takes
some time, and the layout tool has worked out how much. Here Icarus Verilog simulates the cells of
the PDK (the factory's library) with these delays, for one corner: `slow` for 1.08 V and 125
degrees, where everything is slowest, or `fast` for 1.32 V and -40 degrees. In every clock 23 of the
24 outputs are compared with the Lean model, and MISO bit by bit with the values that the host reads
(stimulus.py).

Icarus Verilog leaves out two things. It has no `ifnone` and no delay that depends on the other
inputs of a cell. So each pair of an input and an output gets one delay, the largest of its cases in
the slow corner and the smallest in the fast one. And it doesn't check set-up and hold times (how
long an input has to be stable around the clock edge). The timing analysis of the layout flow does
that, and it has no violation in any corner.

A delay that is missing in the file would count as zero, so we check that they are all there. Every
path from an input to an output in the PDK's model of a cell needs one, and so does every wire to an
input of such a cell or to an output pin, for the rise and for the fall (an asynchronous reset has
only one of the two). If the delay of a path depends on the other inputs, the model has the path
once for each condition and once for all other cases. Each of these needs its own delay, since
without one of them the largest or the smallest of the others may be the wrong one. Only numbers
count, and an empty `()` is no delay.

It ends with an error if a delay is missing, if the outputs change without any delay, if an output
or a bit is wrong, or if Icarus Verilog has something to say about the file. test_delays.py takes
one delay away at a time to see that it does.

IVERILOG is the directory of iverilog, iverilog-vpi and vvp (version 13) if they are not on the
PATH. Reading the delays takes most of an hour, on one core.
"""
import argparse
import os
import pathlib
import re
import subprocess
import sys
import tempfile

import stimulus

HERE = pathlib.Path(__file__).resolve().parent
KEYS = ["scenario", "corner", "clocks", "differ", "bits read", "wrong", "output changes", "latest change, ns"]
SPECIFY = re.compile(r"\bspecify\b.*?\bendspecify\b", re.S)
INSTANCE = re.compile(r"\(INSTANCE ([^)]*)\)")
NUMBERS = re.compile(r"-?\d+(\.\d+)?(:-?\d+(\.\d+)?){2}")
EDGES = "rise", "fall"
CASE = re.compile(r"(?:\bifnone\b|\bif\s*\(((?:[^()]|\([^()]*\))*)\))?\s*(\(\s*((?:posedge\s+|negedge\s+)?\w+)\s*=>\s*(\(?\w+)[^;]*?\)\s*=\s*0\s*;)")


def cells(text):
    """The Verilog of the cells with only one path for each pair of input and output."""
    def block(m):
        """The `specify` block of one cell, which has its paths."""
        seen = set()

        def path(k):
            """A path if it's the first one between these two pins, otherwise nothing."""
            new = (k[3], k[4]) not in seen
            seen.add((k[3], k[4]))
            return "\n\t\t" + k[2] if new else "\n"
        return CASE.sub(path, m[0])
    text = SPECIFY.sub(block, text)
    assert not re.search(r"\bif(none)?\b", "".join(SPECIFY.findall(text))), "a delay with a condition is left"
    return text


def when(condition):
    """The condition of a path, in words. COND in the delay file has the same text as `if` in the
    PDK's model. The path for all other cases has no condition in either of them."""
    return " if " + " ".join(condition.split()) if condition else ""


def needed(netlist, models):
    """Everything that needs a delay, as pairs (where, edge): the paths of the cells, one for each
    condition, the wires to a cell that has a path, and the wires to the output pins. Also the
    number of these cells."""
    paths, inputs, need, cells = {}, {}, set(), 0
    for m in re.finditer(r"^module (\w+).*?^endmodule", models, re.M | re.S):
        for condition, text, a, y in CASE.findall("".join(SPECIFY.findall(m[0]))):
            to = re.search(r"([+-]):\s*1'b([01])", text)               # an asynchronous set or reset only moves the output one way
            for edge in ((to[1] == "+") != (to[2] == "1"),) if to else (0, 1):
                paths.setdefault(m[1], []).append((a.split()[-1], y.strip("("), when(condition), edge))
        inputs[m[1]] = set(re.findall(r"\w+", " ".join(re.findall(r"^\s*input\s([^;]*);", m[0], re.M))))
    for kind, name, pins in re.findall(r"^\s*(\w+)\s+\\?(\S+)\s+\(([^;]*)\)\s*;", netlist, re.M):
        if kind in paths:
            cells += 1
            assert len(set(paths[kind])) == len(paths[kind]), f"{kind} has two paths that look the same in a delay file"
            need.update((f"from {a} to {y} of {name}{case}", edge) for a, y, case, edge in paths[kind])
            need.update((f"on the wire to {name}.{p}", edge) for p in re.findall(r"\.(\w+) *\( *[^ )]", pins) if p in inputs[kind] for edge in (0, 1))
    assert cells == sum(w in paths for w in re.findall(r"\w+", netlist)), "a cell of the netlist is not read"
    for high, low, name in re.findall(r"^\s*output (?:\[(\d+):(\d+)\] )?(\w+);", netlist, re.M):
        need.update((f"on the wire to {name}" + (f"[{i}]" if high else ""), edge) for i in range(int(low or 0), int(high or 0) + 1) for edge in (0, 1))
    return need, cells


def given(values):
    """The edges for which an entry has numbers. Its first value is for the rise and the second for
    the fall, and a single one is for both."""
    v = re.findall(r"\(([^()]*)\)", values)
    return {edge for edge in (0, 1) if v and NUMBERS.fullmatch(v[min(edge, len(v) - 1)])}


def merge(text, pick):
    """The delay file (SDF) with one delay for each pair of input and output of a cell. The delays
    of the wires stay as they are. Also the edges that have a delay, {where: edges}, with the places
    written as in `needed`."""
    head, *rest = re.split(r"(?=^ \(CELL$)", text, flags=re.M)
    out, have = [head], {}

    def entry(where, values):
        """Note the edges of an entry. If a place has several entries, each of them needs its
        numbers."""
        have[where] = have.get(where, {0, 1}) & given(values)
    for c in rest:
        if "INTERCONNECT" in c:
            for end, values in re.findall(r"\(INTERCONNECT \S+ (\S+)((?: \([^()]*\))+)\)", c.replace("\\", "")):
                entry(f"on the wire to {end}", values)
            out.append(c)
            continue
        cases = {}
        for condition, a, y, r in re.findall(r"(?:\(COND ([^\n]*?)\s*)?\(IOPATH (\([^()]*\)|\S+) (\S+)((?: \([^()]*\))+)", c):
            cases.setdefault((a, y), []).append([tuple(float(x) if x else None for x in t.split(":")) for t in re.findall(r"\(([^()]*)\)", r)])
            entry(f"from {a.strip('()').split()[-1]} to {y} of {INSTANCE.search(c)[1]}".replace("\\", "") + when(condition), r)
        if not cases:
            continue
        kind, name = re.search(r'\(CELLTYPE "[^"]*"\)', c)[0], INSTANCE.search(c)
        lines = []
        for (a, y), delays in cases.items():
            edges = []
            for k in range(max(map(len, delays))):
                d = [t[k] for t in delays if len(t) > k and None not in t[k]]
                edges.append("(" + ":".join(f"{pick(x[j] for x in d):.3f}" for j in range(3)) + ")" if d else "()")
            lines.append(f"    (IOPATH {a} {y} {' '.join(edges)})")
        out.append(f" (CELL\n  {kind}\n  {name[0]}\n  (DELAY\n   (ABSOLUTE\n" + "\n".join(lines) + "\n   )\n  )\n )\n")
    return "".join(out) + ("" if out[-1].rstrip().endswith(")\n)") else ")\n"), have


def main():
    """Check the delay file, run the simulation, and print and write the table."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("netlist")
    ap.add_argument("pdk")
    ap.add_argument("sdf")
    ap.add_argument("corner", choices=["slow", "fast", "zero"])
    ap.add_argument("--work", default=None)
    ap.add_argument("--parts", type=int, default=4)
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    assert 1 <= a.parts <= 9 and (a.corner == "zero") == (a.sdf == "none")
    work, pdk, icarus = pathlib.Path(a.work or tempfile.mkdtemp()).resolve(), pathlib.Path(a.pdk).resolve(), os.environ.get("IVERILOG")
    work.mkdir(parents=True, exist_ok=True)
    tool = lambda name: str(pathlib.Path(icarus) / name) if icarus else name
    (work / "cells.v").write_text(cells((pdk / "sg13cmos5l_stdcell.v").read_text()))
    flags = ["-gno-specify"]
    if a.corner != "zero":
        text, have = merge(pathlib.Path(a.sdf).read_text(), {"slow": max, "fast": min}[a.corner])
        (work / "delays.sdf").write_text(text)
        flags = ["-gspecify", "-ginterconnect", '-DSDF="delays.sdf"', "-T", {"slow": "max", "fast": "min"}[a.corner]]
        need, count = needed(pathlib.Path(a.netlist).read_text(), (pdk / "sg13cmos5l_stdcell.v").read_text())
        there = [where.split(" if ")[0] for where, edges in have.items() if edges]
        wires = sum(place.startswith("on the wire") for place in there)
        print(f"delays: {len(there) - wires:,} from input to output of a cell ({len(set(there)) - wires:,} pairs of the two), {wires:,} of wires, for {count:,} cells", flush=True)
        if not count:
            sys.exit("no cell of the netlist has a path in the PDK's models")
        missing = need - {(where, edge) for where, edges in have.items() for edge in edges}
        if missing:
            where, edge = min(missing)
            sys.exit(f"{len(missing):,} of {len(need):,} delays are missing in the file, for example that of a {EDGES[edge]} {where}")
    part = stimulus.parts(a.parts)
    for i, p in enumerate(part):
        (work / f"part{i}.hex").write_text("\n".join(x for s in p for x in s[1]) + "\n")
        (work / f"part{i}.out").unlink(missing_ok=True)
    longest = max(sum(len(s[1]) for s in p) for p in part)
    with open(work / "icarus.log", "w") as log:
        def run(*cmd):
            """Run a command in the working directory, and end with an error if it fails."""
            if subprocess.run(cmd, cwd=work, stdout=log, stderr=subprocess.STDOUT).returncode:
                sys.exit(f"{cmd[0]} failed, see {work}/icarus.log")
        run(tool("iverilog-vpi"), str(HERE / "split.c"))
        run(tool("iverilog"), "-g2012", *flags, f"-Ptb.PARTS={a.parts}", f"-Ptb.LINES={longest + 1}", "-s", "tb", "-o", "tb.vvp", str(HERE / "delays.v"), "cells.v",
            str(pdk / "sg13cmos5l_udp.v"), str(pathlib.Path(a.netlist).resolve()))
        run(tool("vvp"), "-M", ".", "-m", "split", "-n", "tb.vvp")
    messages = [x for x in (work / "icarus.log").read_text().splitlines() if "SDF" in x]
    for m in messages[:5]:
        print("SDF:", m)
    rows = []
    for i, p in enumerate(part):
        text = (work / f"part{i}.out").read_text().splitlines()
        assert text[-1:] == ["end"], f"part {i} did not finish"
        for x in text:
            if x.startswith("#"):
                print(x[2:])
        found = [x.split()[1:] for x in text if x.startswith("scenario")]
        assert len(found) == len(p)
        for (name, lines, reads), (_, clocks, differ, bits, wrong, changes, late) in zip(p, found):
            assert int(clocks) == len(lines) - stimulus.RESET and int(bits) == 32 * reads, name
            rows.append([name, a.corner, int(clocks), int(differ), int(bits), int(wrong), int(changes), float(late)])
    rows.sort()
    if a.out:
        pathlib.Path(a.out).write_text("\n".join("\t".join(map(str, r)) for r in [KEYS, *rows]) + "\n")
    total = [sum(r[k] for r in rows) for k in range(2, 7)]
    print(f"{a.corner}: scenarios {len(rows)}, clocks {total[0]:,}, differ {total[1]}, bits read {total[2]:,}, wrong {total[3]}, output changes {total[4]:,}, "
          f"the latest {max(r[7] for r in rows)} ns after the clock edge, messages about the delay file {len(messages)}")
    if a.corner != "zero" and not max(r[7] for r in rows):
        sys.exit("the outputs change without any delay")
    sys.exit(bool(total[1] or total[3] or messages))


if __name__ == "__main__":
    main()
