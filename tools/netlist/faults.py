#!/usr/bin/env python3
"""Inject one random fault at a time and see which checks catch it.

    faults.py [--faults N] [--states N] [--seed S] [--jobs N] [--work DIR] [--out FILE.tsv]

The circuit is what Yosys makes from src/ before any optimization (circuit.py), about 70,000 gates
and 2,702 registers. A fault is in one place. The output of a gate is stuck at 0 or at 1, or
inverted, or there is another gate in its place, or one input comes from another net, or a register
starts with the other value or takes the next value of another register. The bits that the Verilog
leaves open are 0 here, and in steps 3 and 4 the registers of the machine that isn't built stay at
their reset value. Then:

1. All scenarios, on 512 copies of the chip at once (faults.c). Does a pin differ from the Lean
   model in any clock, or a bit that the host reads? This is what test/ compares.
2. Of the faults that no scenario finds, those that change a reset value. We see them by comparing
   the reset values, and nothing has to run for that.
3. For the others, one clock from random states. Does a next value or an output differ from the chip
   without the fault?
4. For the rest, a comparison of the two circuits for all states. Either ABC (a part of Yosys) shows
   that they are equal, so the fault changes nothing, or a SAT solver finds a state in which they
   aren't.

So every fault that is found changes a reset value, or a next value or an output in some state.
equal.py (the netlist against the Verilog) compares the reset values and looks at all states, so it
can't miss one. The theorems in lean/Rtl (the Verilog against the model) are about every run from
reset, and such a run may not reach the states in steps 3 and 4. If the solvers leave a fault open,
this script ends with an error.

CC is the C compiler, gcc or clang, and YOSYS is the command for Yosys, if it isn't `yosys`. This
takes an hour on one core, or less.
"""
import argparse
import collections
import concurrent.futures
import heapq
import json
import os
import pathlib
import random
import struct
import subprocess
import sys
import tempfile

import stimulus
from circuit import AND, MUX, NOT, OR, XOR, fraig, near, source, yosys

HERE = pathlib.Path(__file__).resolve().parent
KINDS = ["stuck at 0", "stuck at 1", "inverted", "another gate", "another input", "another reset value", "next value of another register"]
SHARE = [15, 15, 15, 25, 25, 2.5, 2.5]
GATE, INPUT, RESET, REGISTER = range(3, 7)
SWAPPED = 5                                                              # a multiplexer with its data inputs swapped
KEYS = ["fault", "kind", "where", "found by", "scenarios that find it", "first clock", "in"]
Fault = collections.namedtuple("Fault", "kind place pin other level")


class Chip:
    """The circuit with its nets numbered as faults.c wants them: the constants, the registers, the
    input pins, then the gates level by level. A gate of one level only reads from lower ones."""

    def __init__(self, c, rnd):
        clk, rst = c.pins["clk", 0], c.pins["rst_n", 0]
        assert all(r.clock == clk and r.reset == rst for r in c.regs), "a register with another clock or reset"
        self.regs, self.still = c.regs, {r.q for r in c.still(c.regs, rnd)}
        level = collections.defaultdict(int)
        for g in c.gates:
            level[g.y] = 1 + max(level[x] for x in (g.a, g.b, g.s))
        self.lines = sorted(c.gates, key=lambda g: (level[g.y], g.op))
        pins = [("ui_in", i) for i in range(8)] + [("uio_in", i) for i in range(8)] + [("ena", 0), ("rst_n", 0), ("clk", 0)]
        self.pins = [2 + len(c.regs) + i for i in range(len(pins))]
        self.base = 2 + len(c.regs) + len(pins)
        n = {0: 0, 1: 1, **dict.fromkeys([*c.open, *c.floating], 0)}
        n.update({r.q: 2 + i for i, r in enumerate(c.regs)})
        n.update({c.pins[k]: i for k, i in zip(pins, self.pins)})
        n.update({g.y: self.base + i for i, g in enumerate(self.lines)})
        self.gates = [(g.op, n[g.a], n[g.b], n[g.s]) for g in self.lines]
        self.level = [level[g.y] for g in self.lines]
        self.next = [n[r.d] for r in c.regs]
        self.outs = [n[c.pins[k, i]] for k in ("uio_out", "uio_oe", "uo_out") for i in range(8)]

    def write(self, path):
        """Write the circuit for faults.c."""
        runs = []
        for i, (op, *_) in enumerate(self.gates):
            if not runs or runs[-1][:2] != [self.level[i], op]:
                runs.append([self.level[i], op, i, i])
            runs[-1][3] = i + 1
        flat = [len(self.regs), self.base, len(runs), len(self.gates)] + [x for r in runs for x in r] + [x for g in self.gates for x in g[1:]]
        flat += [x for r, d in zip(self.regs, self.next) for x in (d, r.init, int(r.q in self.still))] + self.outs + self.pins[:18]
        path.write_bytes(struct.pack(f"{len(flat)}i", *flat))

    def draw(self, rnd):
        """A random fault."""
        kind, = rnd.choices(range(7), SHARE)
        if kind in (RESET, REGISTER):
            place, other = rnd.randrange(len(self.regs)), 0
            while kind == REGISTER and (other := rnd.randrange(len(self.regs))) == place:
                pass
            return Fault(kind, place, 0, other, 0)
        place = rnd.randrange(len(self.gates))
        while kind == GATE and self.gates[place][0] == NOT:              # that would be the same as an inverted output
            place = rnd.randrange(len(self.gates))
        op, *ends = self.gates[place]
        pin = other = 0
        if kind == GATE:
            pin = SWAPPED if op == MUX else rnd.choice([x for x in (AND, OR, XOR) if x != op])
        if kind == INPUT:
            pin = rnd.randrange({NOT: 1, MUX: 3}.get(op, 2))
            sources = [*range(2, self.pins[16]), *range(self.base, self.base + self.end[self.level[place] - 1])]      # registers, input pins, gates of lower levels
            while (other := rnd.choice(sources)) == ends[pin]:
                pass
        return Fault(kind, place, pin, other, self.level[place])

    def faults(self, n, rnd):
        """`n` random faults."""
        self.end = {0: 0, **{v: i + 1 for i, v in enumerate(self.level)}}      # the end of each level in the list of gates
        return [self.draw(rnd) for _ in range(n)]

    def where(self, f):
        """The name of the register, or the line of the Verilog, where a fault is."""
        return min(self.regs[f.place].names, key=lambda x: (len(x), x)) if f.kind in (RESET, REGISTER) else self.lines[f.place].line


def simulate(program, work, faults, jobs, *mode):
    """Run faults.c: [(how often found, first clock or state, scenario)], in the order of `faults`."""
    def batch(b):
        """The results for 511 faults, which go together with one chip that has none."""
        part = sorted(range(b, min(b + 511, len(faults))), key=lambda i: (faults[i].level, faults[i].place))
        path = work / f"batch{b // 511}.bin"
        path.write_bytes(struct.pack(f"{1 + 5 * len(part)}i", len(part), *(x for i in part for x in faults[i])))
        r = subprocess.run([str(program), str(work / "circuit.bin"), str(path), *map(str, mode)], capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"faults.c: exit {r.returncode}: {r.stderr}")
        print(f"  batch {b // 511}: {r.stderr.strip()}", flush=True)
        return list(zip(part, (tuple(map(int, x.split())) for x in r.stdout.splitlines())))
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        found = dict(x for r in pool.map(batch, range(0, len(faults), 511)) for x in r)
    return [found[i] for i in range(len(faults))]


class Graph:
    """A circuit of AND gates and inverters that has each gate only once. A signal is twice the
    number of a node, plus 1 for the inverse. 0 and 1 are the constants."""

    def __init__(self, inputs):
        self.base, self.nodes, self.known = inputs + 1, [], {}

    def both(self, a, b):
        """AND of two signals."""
        a, b = min(a, b), max(a, b)
        if a == 0 or a == b ^ 1:
            return 0
        if a == 1 or a == b:
            return b
        if (a, b) not in self.known:
            self.known[a, b] = 2 * (self.base + len(self.nodes))
            self.nodes.append((a, b))
        return self.known[a, b]

    def either(self, a, b):
        """OR of two signals."""
        return self.both(a ^ 1, b ^ 1) ^ 1

    def differ(self, a, b):
        """XOR of two signals."""
        return self.either(self.both(a, b ^ 1), self.both(a ^ 1, b))

    def gate(self, op, a, b, s):
        """The signal of a gate of the chip."""
        if op == NOT:
            return a ^ 1
        if op == AND:
            return self.both(a, b)
        if op == OR:
            return self.either(a, b)
        if op == XOR:
            return self.differ(a, b)
        if op == SWAPPED:
            a, b = b, a
        return a if a == b else self.either(self.both(a, s ^ 1), self.both(b, s))


def compare(chip, faults, work, jobs):
    """For each fault True if some state shows it, False if none does, and None if the solvers don't
    say. This builds one circuit with an output for each fault, which is 1 if a next value or a pin
    differs."""
    pins = {n: None for n in chip.pins[:16]}
    free = [*pins, *(2 + i for i, r in enumerate(chip.regs) if r.q not in chip.still)]
    g, val = Graph(len(free)), {0: 0, 1: 1, chip.pins[16]: 1, chip.pins[17]: 1, chip.pins[18]: 0}
    val.update({n: 2 * (i + 1) for i, n in enumerate(free)})
    val.update({2 + i: r.init for i, r in enumerate(chip.regs) if r.q in chip.still})
    readers = collections.defaultdict(list)
    for i, (op, *ends) in enumerate(chip.gates):
        val[chip.base + i] = g.gate(op, *(val[x] for x in ends))
        for x in set(ends):
            readers[x].append(i)
    seen = {*chip.next, *chip.outs}
    out = {}
    moved = 0
    for i, r in enumerate(chip.regs):
        if r.q in chip.still:
            moved = g.either(moved, val[chip.next[i]] ^ r.init)
    out["still"] = moved                                                 # has to be 0, so that the registers that we took for constants are constants
    for k, f in enumerate(faults):
        if f.kind == REGISTER:
            out[k] = g.differ(val[chip.next[f.place]], val[chip.next[f.other]])
            continue
        op, *ends = chip.gates[f.place]
        y = chip.base + f.place
        if f.kind == INPUT:
            ends[f.pin] = f.other
        v = g.gate(f.pin if f.kind == GATE else op, *(val[x] for x in ends))
        v = [0, 1, v ^ 1, v, v][f.kind]
        new = {y: v} if v != val[y] else {}
        todo = list(readers[y]) if new else []
        heapq.heapify(todo)
        queued = set(todo)
        while todo:                                                      # the gates behind the fault, in order
            i = heapq.heappop(todo)
            op, *ends = chip.gates[i]
            v = g.gate(op, *(new.get(x, val[x]) for x in ends))
            if v != val[chip.base + i]:
                new[chip.base + i] = v
                for j in readers[chip.base + i]:
                    if j not in queued:
                        queued.add(j)
                        heapq.heappush(todo, j)
        d = 0
        for n in sorted(new):
            if n in seen:
                d = g.either(d, g.differ(new[n], val[n]))
        out[k] = d
    ask = {k: v for k, v in out.items() if v > 1}
    need, stack = set(), [v >> 1 for v in ask.values()]
    while stack:
        i = stack.pop()
        if i >= g.base and i not in need:
            need.add(i)
            stack += [x >> 1 for x in g.nodes[i - g.base]]
    inverted = set()

    def name(x):
        """The name of a signal in Yosys's text format."""
        if x & 1:
            inverted.add(x >> 1)
        return f"\\{'i' if x & 1 else 'n'}{x >> 1}"
    cells = [f"  cell $_AND_ $a{i}\n    connect \\A {name(g.nodes[i - g.base][0])}\n    connect \\B {name(g.nodes[i - g.base][1])}\n    connect \\Y \\n{i}\n  end" for i in sorted(need)]
    cells += [f"  connect \\f_{k} {name(v)}" for k, v in ask.items()]
    cells += [f"  cell $_NOT_ $i{i}\n    connect \\A \\n{i}\n    connect \\Y \\i{i}\n  end" for i in sorted(inverted)]
    wires = [f"  wire input {i} \\n{i}" for i in range(1, g.base)] + [f"  wire output {g.base + i} \\f_{k}" for i, k in enumerate(ask)]
    wires += [f"  wire \\n{i}" for i in sorted(need)] + [f"  wire \\i{i}" for i in sorted(inverted)]
    (work / "rest.il").write_text("\n".join(["module \\top", *wires, *cells, "end", ""]))
    yosys(f"read_rtlil {work}/rest.il\nhierarchy -top top\nabc -g AND -script {fraig(100000)}\nopt_clean\nwrite_rtlil {work}/rest_done.il\nwrite_json {work}/rest_done.json\n", work / "rest.log")
    ports = json.loads((work / "rest_done.json").read_text())["modules"]["top"]["ports"]
    verdict = {k: bool(v) for k, v in out.items() if v < 2}
    verdict.update({k: ports[f"f_{k}"]["bits"] == ["1"] for k in ask if isinstance(ports[f"f_{k}"]["bits"][0], str)})
    left = [k for k in ask if k not in verdict]

    def sat(j):
        """Ask the SAT solver about every `jobs`-th of the faults that are left."""
        log = work / f"sat{j}.log"
        yosys(f"read_rtlil {work}/rest_done.il\n" + "".join(f"log fault {k}\nsat -timeout 300 -prove f_{k} 0 top\n" for k in left[j::jobs]), log)
        now = {}
        for x in log.read_text().splitlines():
            if x.startswith("fault "):
                k = x.split()[1]
            if x.startswith("SAT proof finished"):
                now[k if k == "still" else int(k)] = "model found: FAIL" in x
        return now
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for now in pool.map(sat, range(min(jobs, len(left)))):
            verdict.update(now)
    assert verdict.pop("still") is False, "a register that was taken for a constant changes"
    solved = len(set(left) - {"still"})
    print(f"  {len(faults)} faults: ABC shows that {len(faults) - solved} change nothing, the SAT solver looks at {solved}", flush=True)
    return [verdict.get(k) for k in range(len(faults))]


def main():
    """Draw the faults, take the four steps, and print and write the table."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--faults", type=int, default=5110)
    ap.add_argument("--states", type=int, default=100000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--work", default=None)
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    work, rnd = near(a.work or tempfile.mkdtemp()), random.Random(a.seed)
    work.mkdir(parents=True, exist_ok=True)
    program = (work / "faults").resolve()
    subprocess.run([os.environ.get("CC", "gcc"), "-O3", "-march=native", "-o", str(program), str(HERE / "faults.c")], check=True)
    c = source(work)
    chip = Chip(c, rnd)
    chip.write(work / "circuit.bin")
    print(f"the circuit: {c.about()}; {len(chip.still)} registers keep their reset value", flush=True)
    faults = chip.faults(a.faults, rnd)
    part, = stimulus.parts(1)
    (work / "stimulus.hex").write_text("\n".join(x for s in part for x in s[1]) + "\n")
    print(f"1. {len(faults):,} faults, {len(part)} scenarios", flush=True)
    by_scenario = simulate(program, work, faults, a.jobs, "scenarios", work / "stimulus.hex")
    left = [i for i, r in enumerate(by_scenario) if not r[0]]
    resets = {i for i in left if faults[i].kind == RESET}
    print(f"2. {len(left):,} faults that no scenario finds, {len(resets)} of them another reset value", flush=True)
    left = [i for i in left if i not in resets]
    print(f"3. {len(left):,} faults, {a.states:,} random states", flush=True)
    by_state = dict(zip(left, simulate(program, work, [faults[i] for i in left], a.jobs, "states", a.seed, a.states)))
    left = [i for i in left if not by_state[i][0]]
    print(f"4. {len(left):,} faults that no random state shows", flush=True)
    by_all = dict(zip(left, compare(chip, [faults[i] for i in left], work, a.jobs)))
    rows, files = [], collections.defaultdict(collections.Counter)
    for i, f in enumerate(faults):
        n, clock, scenario = by_scenario[i]
        how = "scenarios" if n else "reset value" if i in resets else "random state" if by_state[i][0] else {True: "comparison", False: "changes nothing", None: "open"}[by_all[i]]
        rows.append([i, KINDS[f.kind], chip.where(f), how, n, clock if n else "", part[scenario][0] if n else ""])
        files[chip.where(f).split(":")[0] if f.kind < RESET else "a register"][how] += 1
    if a.out:
        pathlib.Path(a.out).write_text("\n".join("\t".join(map(str, r)) for r in [KEYS, *rows]) + "\n")
    count = collections.Counter(r[3] for r in rows)
    real = len(rows) - count["changes nothing"] - count["open"]
    print(f"faults {len(rows):,}: {count['changes nothing']:,} change nothing, {count['open']} open, {real:,} change something")
    print(f"of the {real:,}: found by the scenarios {count['scenarios']:,} ({count['scenarios'] / real:.2%}), by comparing the reset values {count['reset value']:,}, "
          f"by one clock from a random state {count['random state']:,}, by the comparison for all states {count['comparison']:,}")
    for name, n in sorted(files.items(), key=lambda x: -sum(x[1].values())):
        print(f"  {name or 'no source line'}: {sum(n.values()):,} faults, {n['scenarios']:,} found by the scenarios, {n['reset value'] + n['random state'] + n['comparison']:,} not, "
              f"{n['changes nothing']:,} change nothing")
    if count["open"]:
        sys.exit(f"open: {count['open']} faults, for which ABC and the SAT solver gave no answer")


if __name__ == "__main__":
    main()
