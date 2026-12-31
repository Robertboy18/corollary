#!/usr/bin/env python3
"""Compare sampled PIO programs on Corollary and an RP2040 emulator clock by clock.

    compare.py DIR [--seed 7] [--clocks 960] [--jobs 6] [--out results.tsv]

DIR has the files of files.tsv, 1,500 PIO files drawn at random from GitHub (see fetch.py). Each
program goes through tools/pio2corollary.py. The ones that it accepts and that the emulator can
judge are loaded into the Verilog with the driver in host/, through the SPI pins, and run in Icarus
Verilog. Both sides get the same four FIFO words and the same random levels on GPIO 0 to 7, and the
outputs are GPIO 8 to 14. Compared: those seven pins, X, Y, ISR, OSR and the
level of the RX FIFO in every clock, and the received words.

The model and the Verilog could share a wrong idea of how the RP2040 behaves. The emulator is
somebody else's reading of the same datasheet, so such a mistake would show here.

This needs Python 3.10, iverilog, pioasm (tools/build_pioasm.sh) and the emulator:

    pip install rp2040-pio-emulator==0.88.0
"""
import argparse, collections, csv, functools, pathlib, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent; ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "host")]
import corollary_host, pio2corollary
from sample import programs
from pioemu import ShiftRegister, State, emulate, instruction_decoder

ap = argparse.ArgumentParser(); ap.add_argument("dir", type=pathlib.Path)
ap.add_argument("--seed", type=int, default=7); ap.add_argument("--clocks", type=int, default=960)
ap.add_argument("--jobs", type=int, default=6); ap.add_argument("--out", default=str(HERE / "results.tsv"))
args = ap.parse_args(); T = args.clocks
START, LATENCY = 4, 2       # clocks from the end of the write that switches the machine on to its first instruction, and from a pad to the machine

class Recorder(corollary_host.Corollary):
    """The driver, but it notes its register writes down and doesn't send them."""
    def __init__(self):
        self.log, self._loads, self._gpio_inv, self._enabled, self._config_writes, self.timeout_ms = [], [], {}, 0, {}, 10 ** 9
    def write(self, addr, value): self.log.append((addr, value))
    def read(self, addr): return 0

def not_judged(p):
    """Why the emulator can't judge this program, or None if it can. Either it lacks something, or
    our set-up doesn't cover the program."""
    side = p.get("sideset") or {}
    if side.get("optional"): return "optional side-set"
    if side.get("pindirs"): return "side-set on pin directions"
    if p["wrap"] == 0 and len(p["instructions"]) > 1: return "wrap at address 0"
    for i in p["instructions"]:
        w = int(i["hex"], 16); op, a, b = w >> 13, (w >> 5) & 7, w & 31
        if op == 6 or op == 1 and a & 3 == 2: return "IRQ flags"
        if op == 1 and b > 7: return "waits for a pin above 7"
        if op in (3, 7) and a == 4: return "pin directions"
        if (op, a) in ((3, 7), (5, 4)): return "exec"
        if op == 5 and b & 7 == 5: return "mov status"

def frame(addr, value):
    """One SPI write on ui_in[2:0] = CS_n, MOSI, SCK, with eight clocks for each bit."""
    out = [0] * 4
    for k in range(39, -1, -1):
        b = (1 << 39 | addr << 32 | value) >> k & 1; out += [b << 1] * 4 + [b << 1 | 1] * 4
    return out + [0] * 4 + [4] * 8

def setup(key, p):
    """The configuration, the FIFO words, the pads and the SPI signals for one program."""
    g = random.Random(f"{args.seed}/{key}"); side = (p.get("sideset") or {}).get("size", 0)
    cfg = dict(clkdiv=1, out_pins=(8, 7), set_pins=(8, 5), sideset_pins=15 - side if side else 8, in_pins=0, jmp_pin=g.randrange(8),
               out_shift=(g.random() < .5, False, 32), in_shift=(g.random() < .5, False, 32))
    d = Recorder(); d.load(0, pio2corollary.convert(p, **cfg)); words = [g.getrandbits(32) for _ in range(4)]
    for w in words: d.put(0, w)
    d.enable(1); ui = [4] * 8 + [u for a, v in d.log for u in frame(a, v)]; k0 = len(ui) - 16; ui += [4] * (T + 40)
    pads, v = [0xFF] * k0, 0xFF
    while len(pads) < len(ui):
        for b in range(8): v ^= (g.random() < 1 / 16) << b
        pads.append(v)
    return cfg, side, words, ui, pads, k0

def rtl(job):
    """The run on the chip: a tuple of values for each clock, and the memory of the RX FIFO at the
    end."""
    j, (key, p) = job; cfg, side, words, ui, pads, k0 = setup(key, p); f = work / str(j)
    f.with_suffix(".in").write_text("".join(f"{u:02x}{q:02x}\n" for u, q in zip(ui, pads)))
    subprocess.run(["vvp", str(work / "tb.vvp"), f"+in={f}.in", f"+out={f}.out", f"+n={len(ui)}", f"+from={k0 + START}"], check=True, capture_output=True)
    lines = [l.split() for l in open(f"{f}.out")]; f.with_suffix(".in").unlink(); f.with_suffix(".out").unlink()
    return [tuple(int(x, 16) for x in l) for l in lines if len(l) == 6][:T], [int(l[0], 16) for l in lines if len(l) == 1], len(ui)

def emulator(key, p):
    """The same run in the emulator."""
    cfg, side, words, ui, pads, k0 = setup(key, p); code = [int(i["hex"], 16) for i in p["instructions"]]
    def pins(s: State) -> int: return pads[k0 + START + s.clock - LATENCY]
    start = State(pin_directions=0x7F00, transmit_fifo=collections.deque(words), output_shift_register=ShiftRegister(0, 32))
    trace, last = [(0,) * 6], start
    for _, s in emulate(code, stop_when=lambda op, s: s.clock >= T, initial_state=start, input_source=pins, shift_isr_right=cfg["in_shift"][0],
                        shift_osr_right=cfg["out_shift"][0], out_base=8, out_count=7, set_base=8, set_count=5, side_set_base=cfg["sideset_pins"],
                        side_set_count=side, jmp_pin=cfg["jmp_pin"], wrap_target=p["wrapTarget"], wrap_top=p["wrap"]):
        trace += [(s.pin_values >> 8 & 0x7F, s.x_register, s.y_register, s.input_shift_register.contents, s.output_shift_register.contents,
                   len(s.receive_fifo))] * (s.clock - len(trace) + 1); last = s
    return trace[:T], list(last.receive_fifo)

def correct_emulator():
    """Correct two things in version 0.88.0, following the table for MOV in the RP2040's datasheet:
    the destination PINS uses the pins of OUT, and operation 2 reverses the bits."""
    D = instruction_decoder.InstructionDecoder; old = D._decode_mov
    def decode_mov(self, op):
        """The emulator's function for MOV, with these two corrections."""
        self.mov_destinations[0] = functools.partial(instruction_decoder.write_to_pins, self.out_base, self.out_count)
        src = self.mov_sources[op & 7]
        if op >> 3 & 3 != 2 or src is None: return old(self, op)
        keep, self.mov_sources = self.mov_sources, list(self.mov_sources)
        self.mov_sources[op & 7] = lambda s: int(f"{src(s) & 0xFFFFFFFF:032b}"[::-1], 2)
        try: return old(self, op)
        finally: self.mov_sources = keep
    D._decode_mov = decode_mov

table, pool = [], []
for r, p in programs(args.dir, args.jobs):
    row = dict(r, program=p["name"], words=len(p["instructions"])); table.append(row)
    try: pio2corollary.convert(p)
    except pio2corollary.Unsupported as e: row["loads"] = "no: " + str(e).split("\n")[0]; continue
    row["loads"] = "yes"; why = not_judged(p)
    if why: row["equal"] = "not judged: " + why
    else: pool.append((f"{r['blob']}/{p['name']}", p, row))
with tempfile.TemporaryDirectory() as w:
    work = pathlib.Path(w)
    subprocess.run(["iverilog", "-g2012", "-o", str(work / "tb.vvp"), str(HERE / "tb.v"), *map(str, sorted((ROOT / "src").glob("*.sv")))], check=True)
    with ThreadPoolExecutor(args.jobs) as ex: chip = list(ex.map(rtl, enumerate((k, p) for k, p, _ in pool)))
for column in ("equal, emulator as published", "equal"):
    if column == "equal": correct_emulator()
    for (key, p, row), (a, mem, _) in zip(pool, chip):
        b, rx = emulator(key, p); same = a == b and mem[:len(rx)] == rx
        row[column] = "yes" if same else f"no, from clock {next((i for i, (u, v) in enumerate(zip(a, b)) if u != v), T)}"
        row["moves a pin"] = "yes" if len({u[0] for u in a}) > 1 else "no"; row["words received"] = len(rx)
with open(args.out, "w", newline="") as f:
    w = csv.DictWriter(f, ["blob", "repository", "path", "program", "words", "loads", "equal", "equal, emulator as published", "moves a pin", "words received"], delimiter="\t",
                       lineterminator="\n", restval=""); w.writeheader(); w.writerows(table)
n = lambda c, v: sum(row.get(c) == v for row in table)
print(f"{len(table)} distinct programs, {n('loads', 'yes')} accepted, with their instruction words unchanged")
print(f"{len(pool)} judged for {T} clocks each ({sum(c[2] for c in chip)} clocks of the chip with loading): {n('equal, emulator as published', 'yes')} equal, "
      f"{n('equal', 'yes')} with the emulator corrected; {n('moves a pin', 'yes')} move a pin, {sum(int(r.get('words received') or 0) > 0 for r in table)} receive words")
sys.exit(n("equal", "yes") != len(pool))
