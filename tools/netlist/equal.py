#!/usr/bin/env python3
"""Does the layout netlist still implement the Verilog in src/?

    equal.py <netlist.v> <cell library.lib> [--work DIR] [--plant N] [--seed S] [--jobs N]

Both become gates (circuit.py). Then every register is cut open, so its output is a free input that
the two sides share. We compare the next value, the reset pin and the clock pin of each register,
and every output pin of the chip. ABC (a part of Yosys) has to show that each comparison is the
constant 0, for all values of the registers and the input pins at once, and for all values of the
bits that the Verilog leaves open. The reset values of each pair are compared too. So from reset on
the two do the same in every clock, whatever comes in.

Which register is which? The cells only have flip-flops that start at 0. So a register that starts
at 1 is stored inverted, in a flip-flop that has lost its name. The script finds out itself which
one belongs to which register: it evaluates both sides on random values and splits the candidates
until each pair is alone. Registers that only the source has must keep their reset value forever,
and the comparison shows that too. The result doesn't depend on these pairs being right, because
with a wrong pair the comparison fails.

--plant N checks the check. It puts N random faults into the netlist's side, one at a time, and asks
again. A fault can be one that makes no difference, so it's only an error if none of them is
noticed.

YOSYS is the command for Yosys, if it isn't `yosys`.
"""
import argparse
import concurrent.futures
import json
import pathlib
import random
import sys
import tempfile

from circuit import AND, MUX, NOT, OR, OPS, XOR, Gate, fraig, layout, near, source, yosys

CASES = 1 << 15
CELL = {v: k for k, v in OPS.items()}


def pair(src, lay, rnd):
    """[(register of the source, register of the layout, stored inverted)], and the registers of the
    source that never change."""
    byname = {n: r for r in src.regs for n in r.names}
    pairs, nameless = [], []
    for r in lay.regs:
        hit = {byname[n].q: byname[n] for n in r.names if n in byname}
        assert len(hit) < 2, f"one flip-flop has the names of two registers: {sorted(r.names)}"
        if hit:
            pairs.append((*hit.values(), r, False))
        else:
            nameless.append(r)
    used = {s.q for s, _, _ in pairs}
    assert len(used) == len(pairs), "two flip-flops have the name of one register"
    ones, bits = (1 << CASES) - 1, lambda: rnd.getrandbits(CASES)

    def step(key_s, key_l):
        """Random values for all registers, the same for those that may be equal, and the next
        values that they lead to."""
        vs, vl, same = [0] * src.size, [0] * lay.size, {}
        for k in src.inputs:
            vs[src.pins[k]] = vl[lay.pins[k]] = ones if k[0] in ("rst_n", "ena") else bits()
        for s, l, _ in pairs:
            vs[s.q] = vl[l.q] = bits()
        for side, value in ((src, vs), (lay, vl)):
            for n in side.open:
                value[n] = bits()
        for r in still:
            vs[r.q] = ones * r.init
        for key, value, flip in ((key_s, vs, 0), (key_l, vl, ones)):
            for q, k in key.items():
                value[q] = same.setdefault(k, bits()) ^ flip
        src.run(vs, ones)
        lay.run(vl, ones)
        return vs, vl

    still = src.still([r for r in src.regs if r.q not in used], rnd, CASES)
    gone = {r.q for r in still}
    live = [r for r in src.regs if r.q not in used and r.q not in gone]
    # these belong to the flip-flops without a name, and those start at the other value
    key_s, key_l = {r.q: 0 for r in live}, {r.q: 0 for r in nameless}
    while len(set(key_s.values())) < len(live):
        vs, vl = step(key_s, key_l)
        new_s = {r.q: (key_s[r.q], vs[r.d]) for r in live}
        new_l = {r.q: (key_l[r.q], vl[r.d] ^ ones) for r in nameless}
        number = {k: i for i, k in enumerate(sorted(set(new_s.values()) | set(new_l.values())))}
        if len(number) == len(set(key_s.values()) | set(key_l.values())):
            break
        key_s, key_l = {q: number[k] for q, k in new_s.items()}, {q: number[k] for q, k in new_l.items()}
    where = {k: q for q, k in key_l.items()}
    if len(live) != len(nameless) or len(where) != len(nameless) or set(key_s.values()) != where.keys():
        sys.exit(f"{len(live)} registers of the source and {len(nameless)} flip-flops of the netlist are left, and they don't pair up")
    flop = {r.q: r for r in nameless}
    return pairs + [(r, flop[where[key_s[r.q]]], True) for r in live], still


class Comparison:
    """One circuit without registers: both sides on shared inputs, and one output for each
    comparison."""

    def __init__(self, src, lay, pairs, still):
        self.names, self.inputs, self.outputs, self.cells = {}, [], [], []
        self.src, self.lay = src, lay
        name = {("s", 0): "1'0", ("s", 1): "1'1", ("l", 0): "1'0", ("l", 1): "1'1"}

        def inp(label):
            """A new input with this name."""
            self.inputs.append(label)
            return f"\\{label}"
        for k in src.inputs:
            name["s", src.pins[k]] = name["l", lay.pins[k]] = inp(f"pin_{k[0]}_{k[1]}")
        for i, (s, l, inverted) in enumerate(pairs):
            assert s.init == l.init ^ inverted, f"another reset value: {sorted(s.names)}"
            name["s", s.q] = name["l", l.q] = inp(f"reg_{i}")
            if inverted:
                name["l", l.q] = self.gate("$_NOT_", f"\\inv_{i}", name["s", s.q])
        for r in still:
            name["s", r.q] = f"1'{r.init}"
        for tag, side in (("s", src), ("l", lay)):
            for i, y in enumerate(side.open):
                name[tag, y] = inp(f"open_{tag}{i}")
            for y in side.floating:
                name[tag, y] = "1'0"
            for g in side.gates:
                name[tag, g.y] = f"\\{tag}{g.y}"
        self.name = name
        self.shared = len(self.cells)
        for tag, side in (("s", src), ("l", lay)):
            for g in side.gates:
                self.cells.append(self.text(tag, g))
        self.compare = []                                               # (what, one side, other side)
        for i, (s, l, inverted) in enumerate(pairs):
            label = min(s.names, key=lambda n: (len(n), n))
            d = name["l", l.d]
            if inverted:
                d = self.gate("$_NOT_", f"\\dinv_{i}", d)
            self.compare += [(f"next value of {label}", name["s", s.d], d), (f"reset of {label}", name["s", s.reset], name["l", l.reset]),
                             (f"clock of {label}", name["s", s.clock], name["l", l.clock])]
        self.compare += [(f"output {k[0]}[{k[1]}]", name["s", src.pins[k]], name["l", lay.pins[k]]) for k in src.outputs]
        self.compare += [(f"{min(r.names, key=len)} keeps its reset value", name["s", r.d], f"1'{r.init}") for r in still]

    def gate(self, kind, y, a, b=None, s=None):
        """Add a gate, in the text format of Yosys."""
        self.cells.append(f"  cell {kind} ${y[1:]}\n    connect \\A {a}\n" + (f"    connect \\B {b}\n" if b else "") + (f"    connect \\S {s}\n" if s else "") + f"    connect \\Y {y}\n  end")
        self.names[y] = None
        return y

    def text(self, tag, g):
        """The text of a gate of the source ("s") or of the layout ("l")."""
        n = self.name
        self.gate(CELL[g.op], n[tag, g.y], n[tag, g.a], n[tag, g.b] if g.op != NOT else None, n[tag, g.s] if g.op == MUX else None)
        return self.cells.pop()

    def differ(self, work, cells=None, compare=None):
        """The comparisons for which ABC doesn't show that they are the constant 0."""
        cells, compare = cells or self.cells, compare or self.compare
        wires = [f"  wire input {i + 1} \\{n}" for i, n in enumerate(self.inputs)] + [f"  wire output {len(self.inputs) + 1 + i} \\cmp_{i}" for i in range(len(compare))]
        wires += [f"  wire {n}" for n in self.names] + ["  wire \\fault"]
        xors = [f"  cell $_XOR_ $cmp_{i}\n    connect \\A {a}\n    connect \\B {b}\n    connect \\Y \\cmp_{i}\n  end" for i, (_, a, b) in enumerate(compare)]
        work = pathlib.Path(work)
        (work / "compare.il").write_text("\n".join(["module \\top", *wires, *cells, *xors, "end", ""]))
        yosys(f"read_rtlil {work}/compare.il\nhierarchy -top top\nabc -g AND -script {fraig(1000)}\nopt_clean\nwrite_json {work}/compared.json\n", work / "compare.log")
        ports = json.load(open(work / "compared.json"))["modules"]["top"]["ports"]
        return [what for i, (what, _, _) in enumerate(compare) if ports[f"cmp_{i}"]["bits"] != ["0"]]

    def plant(self, rnd):
        """A copy with one fault on the layout's side: what it is, the gates and the comparisons."""
        first, cells, compare = self.shared + len(self.src.gates), list(self.cells), list(self.compare)
        kind = rnd.choice(["gate", "inverted", "input", "registers"])
        i = rnd.randrange(len(self.lay.gates))
        g = self.lay.gates[i]
        while kind == "gate" and g.op == NOT:
            i = rnd.randrange(len(self.lay.gates))
            g = self.lay.gates[i]
        y = self.name["l", g.y]
        if kind == "gate":
            op = rnd.choice([x for x in (AND, OR, XOR) if x != g.op])
            cells[first + i] = self.text("l", g._replace(op=op))
            return f"{CELL[g.op]} {y[1:]} becomes {CELL[op]}", cells, compare
        if kind == "inverted":
            cells[first + i] = cells[first + i].replace(f"connect \\Y {y}", "connect \\Y \\fault") + f"\n  cell $_NOT_ $fault\n    connect \\A \\fault\n    connect \\Y {y}\n  end"
            return f"the output of {CELL[g.op]} {y[1:]} is inverted", cells, compare
        if kind == "input":
            pin = rnd.choice("AB" if g.op != NOT else "A")
            old = self.name["l", g.a if pin == "A" else g.b]
            new = "\\" + rnd.choice([n for n in self.inputs if not n.startswith("open_") and "\\" + n != old])
            cells[first + i] = cells[first + i].replace(f"connect \\{pin} {old}\n", f"connect \\{pin} {new}\n")
            return f"input {pin} of {CELL[g.op]} {y[1:]} comes from {new[1:]} and not from {old.strip(chr(92))}", cells, compare
        a, b = rnd.sample([k for k, c in enumerate(compare) if c[0].startswith("next value")], 2)
        compare[a], compare[b] = (*compare[a][:2], compare[b][2]), (*compare[b][:2], compare[a][2])
        return f"swapped: {compare[a][0]} and {compare[b][0]}", cells, compare


def main():
    """Compare the two, and then plant the faults."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("netlist")
    ap.add_argument("library")
    ap.add_argument("--work", default=None, help="a directory for the circuits and the logs")
    ap.add_argument("--plant", type=int, default=0)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=1)
    a = ap.parse_args()
    work = near(a.work or tempfile.mkdtemp())
    work.mkdir(parents=True, exist_ok=True)
    rnd = random.Random(a.seed)
    src, lay = source(work), layout(near(a.netlist), near(a.library), work)
    print("source:", src.about())
    print("layout:", lay.about(), flush=True)
    assert src.inputs == lay.inputs and src.outputs == lay.outputs, "other pins"
    pairs, still = pair(src, lay, rnd)
    inverted = sum(i for _, _, i in pairs)
    print(f"registers in both: {len(pairs):,}, paired by name {len(pairs) - inverted:,}, stored inverted and paired by what they do {inverted}")
    print(f"registers that only the source has, at their reset value for ever: {len(still)}", flush=True)
    c = Comparison(src, lay, pairs, still)
    n = len(c.compare)
    print(f"comparisons: {n:,} (next value, reset and clock of {len(pairs):,} registers, {len(src.outputs)} output pins, {len(still)} registers that never change)", flush=True)
    bad = c.differ(work)
    print(f"equal: {n - len(bad):,} of {n:,}")
    for what in bad[:20]:
        print("  not shown equal:", what)
    if bad:
        sys.exit(1)

    def one(k):
        """What fault `k` is, and which comparisons notice it."""
        what, cells, compare = faults[k]
        d = work / f"plant{k}"
        d.mkdir(exist_ok=True)
        return what, c.differ(d, cells, compare)
    faults = [c.plant(rnd) for _ in range(a.plant)]
    missed = 0
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for what, bad in pool.map(one, range(a.plant)):
            missed += not bad
            print(f"planted: {what}\t{len(bad)} not equal" + (f", for example {bad[0]}" if bad else ""), flush=True)
    if a.plant:
        print(f"planted faults noticed: {a.plant - missed} of {a.plant}")
        if missed == a.plant:
            sys.exit(1)


if __name__ == "__main__":
    main()
