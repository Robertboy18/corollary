#!/usr/bin/env python3
"""Compare lean/Pio/Spec.lean with an independent PIO emulator on every clock.

    check.py DIR [--seed 7] [--clocks 960] [--auto] [--out results.tsv]
    check.py DIR --scope

The theorems in lean/Pio say that the chip does what the specification says, so the specification
itself has to be right. DIR has the files of ../pio_random/files.tsv (see fetch.py there). The
programs, their configurations, FIFO words and pad levels are those of ../pio_random/compare.py,
which compares the same emulator with the chip. We compare GPIO 8 to 14, X, Y, ISR, OSR, the level
of the RX FIFO, the program counter and the delay that is left at the start of every clock, and the
words in the RX FIFO at the end.

`--auto` gives every program a random choice of autopull and autopush, with random thresholds. The
emulator leaves out four rules of the datasheet about these (REASONS), so not all programs can be
equal then. The first difference of each program is counted under the rule that applies in that
clock, or under "other".

`--scope` runs nothing. It counts the programs that pio2corollary.py accepts and whose words meet
the conditions of the theorem `Pio.every_on_pins`. It also gives each program a random
configuration, and checks that the registers which pio2corollary.py and the driver in host/ write
for it are those of `Pio.Config.chip`, the configuration of the chip in the theorems.

This needs what compare.py needs, except iverilog, and the compiled modules (`lake build Pio`).
"""
import argparse, ast, collections, csv, pathlib, random, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent; ROOT = HERE.parents[1]; RANDOM = ROOT / "tools" / "pio_random"
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "host"), str(RANDOM)]
import pio2corollary
from pioemu import ShiftRegister, State, emulate

ap = argparse.ArgumentParser(); ap.add_argument("dir", type=pathlib.Path)
ap.add_argument("--seed", type=int, default=7); ap.add_argument("--clocks", type=int, default=960); ap.add_argument("--auto", action="store_true")
ap.add_argument("--scope", action="store_true")
ap.add_argument("--jobs", type=int, default=6); ap.add_argument("--out", default="")
args = ap.parse_args(); T = args.clocks

# Take the definitions of compare.py without running it, so that both checks have the same set-up.
source = ast.parse((RANDOM / "compare.py").read_text()); there = {"__name__": "compare", "__file__": str(RANDOM / "compare.py")}
names = lambda n: {x.id for x in ast.walk(n) if isinstance(x, ast.Name)}
keep = [n for n in source.body if isinstance(n, (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.ClassDef))
        or isinstance(n, ast.Assign) and names(n.targets[0]) <= {"HERE", "ROOT", "START", "LATENCY"}]
there.update(args=args, T=T)
exec(compile(ast.Module(keep, []), "compare.py", "exec"), there)
START, LATENCY = there["START"], there["LATENCY"]

def setup(key, p):
    """The configuration, the number of side-set bits, the FIFO words, and the levels of GPIO 0 to 7
    that the machine sees in each clock."""
    cfg, side, words, _, pads, k0 = there["setup"](key, p); g = random.Random(f"auto/{args.seed}/{key}")
    if args.auto:
        for shift in "out_shift", "in_shift": cfg[shift] = (cfg[shift][0], g.random() < .75, g.choice([8, 16, 24, 32, g.randrange(1, 33)]))
    return cfg, side, words, [pads[k0 + START + t - LATENCY] for t in range(T + 40)]

def fields(cfg, p):
    """A configuration as Run.lean wants it, as the fields of the RP2040's registers. `cfg` has it
    as arguments for the converter."""
    side = p["sideset"] or {"size": 0, "optional": False, "pindirs": False}; select, level = cfg.get("mov_status", ("tx", 0))
    out_right, autopull, pull = cfg["out_shift"]; in_right, autopush, push = cfg["in_shift"]
    return [cfg["clkdiv"], side["optional"], side["pindirs"], cfg["jmp_pin"], p["wrap"], p["wrapTarget"], select == "rx", level, pull % 32, push % 32,
            out_right, in_right, autopull, autopush, side["size"], cfg["set_pins"][1], cfg["out_pins"][1], cfg["in_pins"], cfg["sideset_pins"],
            cfg["set_pins"][0], cfg["out_pins"][0]]

def line(key, p):
    """The line for Run.lean about this program."""
    cfg, side, words, pads = setup(key, p); code = [int(i["hex"], 16) for i in p["instructions"]]
    return " ".join(str(int(v)) for v in fields(cfg, p) + [len(code)] + code + [len(words)] + words + pads[:T])

def anything(j, p):
    """A random configuration for program `j`, and the registers of the chip for it, which are what
    the driver writes for the converted program."""
    g = random.Random(f"scope/{args.seed}/{j}"); n = g.randrange; shift = lambda: (n(2) == 1, n(2) == 1, n(1, 33))
    cfg = dict(clkdiv=n(1, 65536), out_pins=(n(32), n(33)), set_pins=(n(32), n(6)), sideset_pins=n(32), in_pins=n(32), jmp_pin=n(32),
               out_shift=shift(), in_shift=shift(), mov_status=(("tx", "rx")[n(2)], n(8)))
    return cfg, [v for _, v in there["Recorder"]()._image(0, pio2corollary.convert(p, **cfg), 0)[1][:4]]

def emulator(key, p):
    """The same run in the emulator. The words after the program are 0, except for a program of one
    word, since the emulator couldn't wrap at 0 then."""
    cfg, side, words, pads = setup(key, p); code = [int(i["hex"], 16) for i in p["instructions"]]
    if len(code) > 1: code += [0] * (32 - len(code))
    def pins(s: State) -> int: return pads[s.clock]
    start = State(pin_directions=0x7F00, transmit_fifo=collections.deque(words), output_shift_register=ShiftRegister(0, 32))
    trace, last = [(0,) * 8], start
    for _, s in emulate(code, stop_when=lambda op, s: s.clock >= T, initial_state=start, input_source=pins, shift_isr_right=cfg["in_shift"][0],
                        shift_osr_right=cfg["out_shift"][0], auto_pull=cfg["out_shift"][1], pull_threshold=cfg["out_shift"][2], auto_push=cfg["in_shift"][1],
                        push_threshold=cfg["in_shift"][2], out_base=8, out_count=7, set_base=8, set_count=5, side_set_base=cfg["sideset_pins"],
                        side_set_count=side, jmp_pin=cfg["jmp_pin"], wrap_target=p["wrapTarget"], wrap_top=p["wrap"]):
        trace += [(s.pin_values >> 8 & 0x7F, s.x_register, s.y_register, s.input_shift_register.contents, s.output_shift_register.contents,
                   len(s.receive_fifo), s.program_counter, s.clock - t) for t in range(len(trace), s.clock + 1)]; last = s
    return trace[:T], list(last.receive_fifo)

REASONS = {"refill": "autopull fills the OSR in a cycle without OUT (3.5.4.2)", "pull": "PULL does nothing while the OSR is full under autopull (3.4.7.2)",
           "push": "an IN that reaches the autopush threshold stalls while the RX FIFO is full (3.5.4.1)",
           "osre": "JMP !OSRE compares with the threshold of autopull, not with 32 (3.4.2.2)"}

def reason(cfg, p, a, b):
    """The rule in REASONS that applies in a clock that starts with the values `a` and ends with
    `b`."""
    w = int(p["instructions"][a[6]]["hex"], 16); op = w >> 13
    if op == 0 and w >> 5 & 7 == 7 and cfg["out_shift"][2] < 32 and not a[7]: return "osre"
    if cfg["in_shift"][1] and op == 2 and a[5] == 4: return "push"
    if cfg["out_shift"][1] and op == 4 and w & 0x80 and not a[7]: return "pull"
    if cfg["out_shift"][1] and a[4] != b[4] and (op != 3 or a[7]): return "refill"
    return "other"

def run(*arguments):
    """Run Run.lean with these arguments."""
    subprocess.run(["lake", "env", "lean", "--run", str(HERE / "Run.lean"), *map(str, arguments)], cwd=ROOT / "lean", check=True)

loaded, pool = [], []
for r, p in there["programs"](args.dir, args.jobs):
    try: pio2corollary.convert(p)
    except pio2corollary.Unsupported: continue
    loaded.append((f"{r['blob']}/{p['name']}", p))
    if not there["not_judged"](p): pool.append(loaded[-1])
if args.scope:
    setups = [anything(j, p) for j, (_, p) in enumerate(loaded)]; words = [[int(i["hex"], 16) for i in p["instructions"]] for _, p in loaded]
    with tempfile.TemporaryDirectory() as w:
        a, b = pathlib.Path(w) / "in", pathlib.Path(w) / "out"
        a.write_text("".join(" ".join(str(int(v)) for v in fields(cfg, p) + [len(ws)] + ws) + "\n" for (cfg, _), (_, p), ws in zip(setups, loaded, words)))
        run("--scope", a, b); rows = [l.split() for l in open(b)]
    assert len(rows) == len(loaded); inside = [r[:2] == ["true", "false"] for r in rows]; quiet = sum(i and r[2] == "false" for i, r in zip(inside, rows))
    blind = sum(i and r[3] == "false" for i, r in zip(inside, rows)); same = sum(list(map(int, r[4:])) == regs for r, (_, regs) in zip(rows, setups))
    joined = sum(p["fifoConfig"] in ("PIO_FIFO_JOIN_TX", "PIO_FIFO_JOIN_RX") for _, p in loaded)
    print(f"{len(loaded)} programs are accepted; the datasheet gives every word of {sum(r[0] == 'true' for r in rows)} a meaning; "
          f"{sum(inside)} of these do not run data as an instruction, and {quiet} of these neither wait for an IRQ flag nor clear one; "
          f"{blind} of the {sum(inside)} look at no pin, so the theorem asks nothing of their run")
    print(f"{same} of {len(loaded)} random configurations give the registers of Config.chip; "
          f"{joined} of the programs ask for joined FIFOs, which pio2corollary.py leaves out with a note")
    sys.exit(same != len(loaded))
with tempfile.TemporaryDirectory() as w:
    a, b = pathlib.Path(w) / "in", pathlib.Path(w) / "out"; a.write_text("".join(line(k, p) + "\n" for k, p in pool))
    run(a, b, T); lines = [l.split() for l in open(b)]
there["correct_emulator"](); table = []
for j, (key, p) in enumerate(pool):
    mine = lines[j * (T + 1):(j + 1) * (T + 1)]; trace, rx = emulator(key, p); cfg = setup(key, p)[0]
    ours = [tuple(map(int, l)) for l in mine[:T]]; got = list(map(int, mine[T][1:]))
    first = next((i for i, (u, v) in enumerate(zip(ours, trace)) if u != v), None if got == rx else T - 1)
    table.append(dict(program=key, equal="yes" if first is None else f"no, from clock {first}",
                      reason="" if first is None else reason(cfg, p, ours[first - 1], ours[first]) if first else "other",
                      autopull=cfg["out_shift"][2] if cfg["out_shift"][1] else "", autopush=cfg["in_shift"][2] if cfg["in_shift"][1] else "",
                      pins="yes" if len({u[0] for u in ours}) > 1 else "no", received=len(rx)))
if args.out:
    with open(args.out, "w", newline="") as f:
        w = csv.DictWriter(f, list(table[0]), delimiter="\t", lineterminator="\n"); w.writeheader(); w.writerows(table)
count = lambda f: sum(bool(f(r)) for r in table)
print(f"{len(pool)} programs for {T} clocks each: {count(lambda r: r['equal'] == 'yes')} equal in every clock; {count(lambda r: r['pins'] == 'yes')} move a pin, "
      f"{count(lambda r: r['received'] > 0)} receive words")
if args.auto:
    print(f"{count(lambda r: r['autopull'] != '')} with autopull, {count(lambda r: r['autopush'] != '')} with autopush")
    for k, v in REASONS.items(): print(f"{count(lambda r: r['reason'] == k)} first differ where {v}")
    print(f"{count(lambda r: r['reason'] == 'other')} other differences")
sys.exit(count(lambda r: r["reason"] == "other" or r["reason"] and not args.auto) > 0)
