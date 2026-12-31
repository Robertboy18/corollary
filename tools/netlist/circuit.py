"""Gate model shared by the netlist scripts.

Yosys makes it, either from the Verilog of src/ without any optimization for a cell library
(`source`), or from the netlist of a finished layout with each cell replaced by its function
(`layout`). That function comes from the Liberty file, in which the factory describes its cells.
After that there are only gates with one output, flip-flops with an asynchronous reset, and the pins
of the chip.

A net (a wire) is a number, and 0 and 1 are the constants. A value is a Python integer with one bit
for each case, so one pass over the gates evaluates thousands of cases at once.
"""
import collections
import itertools
import json
import os
import pathlib
import re
import shlex
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOP = "tt_um_robertboy18_corollary"
YOSYS = shlex.split(os.environ.get("YOSYS", "yosys"))
NOT, AND, OR, XOR, MUX = range(5)
OPS = {"$_NOT_": NOT, "$_AND_": AND, "$_OR_": OR, "$_XOR_": XOR, "$_MUX_": MUX}

Gate = collections.namedtuple("Gate", "op y a b s line")                 # a multiplexer gives b if s = 1 and a otherwise. `line` is the place in the Verilog
Reg = collections.namedtuple("Reg", "names q d clock reset init")        # `names` are all names that the output has


def near(path):
    """The path as seen from the current directory. The Yosys on PyPI runs in a sandbox with a /tmp
    of its own, and with a path like this it finds the files in the real one."""
    return pathlib.Path(os.path.relpath(path))


def yosys(script, log):
    """Run a script. The log is kept, and printed if Yosys stops with an error."""
    log = pathlib.Path(log)
    log.with_suffix(".ys").write_text(script)
    r = subprocess.run([*YOSYS, "-q", "-l", str(log), "-s", str(log.with_suffix(".ys"))], capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"Yosys failed, see {log}:\n{(r.stdout + r.stderr)[-2000:]}")


def fraig(conflicts):
    """The commands with which ABC (the part of Yosys that compares circuits) shows that two nets
    are equal. They are a part of the Yosys command, so ABC, which may have a sandbox of its own,
    needs no file for them."""
    return f"+strash;&get,-n;&fraig,-C,{conflicts};&put"


GATES = "opt_clean\ntechmap\ndffunmap\nopt_expr\nopt_clean\n"


def source(work):
    """The circuit of the Verilog in src/."""
    files = " ".join(str(near(f)) for f in sorted((ROOT / "src").glob("*.sv")))
    yosys(f"read_verilog -sv {files}\nhierarchy -check -top {TOP}\nproc\nflatten\nmemory_map\n{GATES}write_json {work}/source.json\n", f"{work}/source.log")
    return Circuit(f"{work}/source.json")


def layout(netlist, library, work):
    """The circuit of the netlist, with its cells taken from the Liberty file. Filler cells have no
    function and no pins that matter."""
    yosys(f"read_liberty -ignore_miss_func -ignore_miss_dir -ignore_miss_data_latch {library}\nread_verilog {netlist}\nhierarchy -check -top {TOP}\n"
          f"proc\nflatten\n{GATES}write_json {work}/layout.json\n", f"{work}/layout.log")
    return Circuit(f"{work}/layout.json")


class Circuit:
    """Gates in an order in which they can be evaluated, registers and pins, from Yosys's JSON file."""
    def __init__(self, path):
        m = json.load(open(path))["modules"][TOP]
        ends = [bits for c in m["cells"].values() for bits in c["connections"].values()] + [p["bits"] for p in m["ports"].values()]
        fresh = itertools.count(1 + max(b for bits in ends for b in bits if isinstance(b, int)))
        self.open = []                                                   # bits that the Verilog leaves open (x). Each is a net that nothing drives

        def net(bits):
            """The number of the net in this list, which has one bit."""
            bit, = bits
            if isinstance(bit, int):
                return bit
            if bit in "01":
                return int(bit)
            self.open.append(next(fresh))
            return self.open[-1]
        names = collections.defaultdict(set)
        for name, n in m["netnames"].items():
            for i, bit in enumerate(n["bits"]):
                if isinstance(bit, int):
                    names[bit].add(name if len(n["bits"]) == 1 else f"{name}[{n.get('offset', 0) + i}]")
        gates, self.regs = {}, []
        for name, c in m["cells"].items():
            p = c["connections"]
            if c["type"] in OPS:
                line = re.findall(r"(\w+\.sv):(\d+)", c["attributes"].get("src", ""))
                y = net(p["Y"])
                assert y > 1 and y not in gates, f"{name}: a net with two drivers"
                gates[y] = Gate(OPS[c["type"]], y, net(p["A"]), net(p["B"]) if "B" in p else 0, net(p["S"]) if "S" in p else 0, ":".join(line[-1]) if line else "")
            elif re.fullmatch(r"\$_DFF_PN[01]_", c["type"]):
                q = net(p["Q"])
                self.regs.append(Reg(frozenset(names[q]), q, net(p["D"]), net(p["C"]), net(p["R"]), int(c["type"][8])))
            else:
                assert c["type"] == "$scopeinfo", f"{name}: a cell of type {c['type']}"
        self.pins = {(name, i): net([bit]) for name, p in m["ports"].items() for i, bit in enumerate(p["bits"])}
        self.inputs = sorted(k for k in self.pins if m["ports"][k[0]]["direction"] == "input")
        self.outputs = sorted(k for k in self.pins if m["ports"][k[0]]["direction"] == "output")
        known = {0, 1, *self.open} | {r.q for r in self.regs} | {self.pins[k] for k in self.inputs}
        assert not known & gates.keys(), "a net with two drivers"
        self.floating = set()                                            # other nets that nothing drives. They read as 0
        self.gates = []                                                  # a gate comes after its inputs
        for y in [*gates, *(r.d for r in self.regs), *(self.pins[k] for k in self.outputs)]:
            stack = [y]
            while stack:
                y = stack[-1]
                if y in known:
                    stack.pop()
                elif y not in gates:
                    self.floating.add(y)
                    known.add(y)
                else:
                    todo = [x for x in gates[y][2:5] if x not in known]
                    if todo:
                        stack += todo
                        assert len(stack) < 10 ** 6, "a loop of gates"
                    else:
                        self.gates.append(gates[y])
                        known.add(y)
        self.size = 1 + max(known)

    def run(self, value, ones):
        """Evaluate the gates. `value` has the values of the registers, pins and open bits, and gets
        those of all nets. `ones` is the value with a 1 in every case."""
        value[0], value[1] = 0, ones
        for op, y, a, b, s, _ in self.gates:
            if op == AND:
                value[y] = value[a] & value[b]
            elif op == OR:
                value[y] = value[a] | value[b]
            elif op == NOT:
                value[y] = value[a] ^ ones
            elif op == XOR:
                value[y] = value[a] ^ value[b]
            else:
                value[y] = value[a] & ~value[s] | value[b] & value[s]

    def still(self, among, rnd, cases=1 << 15):
        """The registers of `among` that keep their reset value whatever happens, as far as random
        values of the others show it. Whoever uses this still has to prove it."""
        ones, still, quiet = (1 << cases) - 1, list(among), 0

        def bits():
            """Random bits of which a half, a quarter, an eighth, seven eighths and three quarters
            are 1 in turn, because some registers only change when a counter is at zero."""
            x = rnd.getrandbits(cases)
            for _ in range((0, 1, 2, 2, 1)[quiet % 5]):
                x &= rnd.getrandbits(cases)
            return x ^ ones if quiet % 5 > 2 else x
        while quiet < 10:
            value = [0] * self.size
            for n in [*(r.q for r in self.regs), *(self.pins[k] for k in self.inputs), *self.open]:
                value[n] = bits()
            for r in still:
                value[r.q] = ones * r.init
            self.run(value, ones)
            kept = [r for r in still if value[r.d] == ones * r.init]
            quiet = quiet + 1 if len(kept) == len(still) else 0
            still = kept
        return still

    def about(self):
        """How big it is, in one line."""
        return f"{len(self.gates):,} gates, {len(self.regs):,} registers, {len(self.open):,} bits left open, {len(self.floating)} nets without a driver"
