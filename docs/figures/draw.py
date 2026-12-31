#!/usr/bin/env python3
"""Regenerate the docs and README figures with draw.py [--check] [NAME ...]

The script holds the shapes and the words.  Every number comes from a file of this repository, which the table in README.md names, and a
figure whose file says something else than expected is an error.  --check draws nothing and fails if a committed figure differs."""
import argparse, csv, html, json, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import pio2corollary

W = 960
NUMBERS = ["no", "one", "two", "three", "four", "five", "six", "seven", "eight"]

# Some programs that show an SVG take only the first font of a list, so for code that is one that has ∀ and ∈.
CSS = """
.card{fill:#fff}.box{fill:#f3f3f3;stroke:#c2c2c2}.key{fill:#e9f2fc;stroke:#257de0}.slot{fill:#fff;stroke:#c2c2c2}.edge{fill:none;stroke:#c2c2c2;stroke-width:1.5}
.wire{fill:none;stroke:#666;stroke-width:1.3}.tip{fill:#666}.bus{fill:none;stroke:#dedede;stroke-width:9}.chip{fill:none;stroke:#257de0;stroke-width:2}.thin{stroke-width:1.3}.zoom{fill:#257de0;fill-opacity:.05;stroke:#c2c2c2}
.bar{fill:#257de0}.axis{fill:none;stroke:#c2c2c2}
text{font:12px system-ui,-apple-system,"Segoe UI",Helvetica,Arial,sans-serif;fill:#191919}
.name{font-size:13px;font-weight:600}.small{font-size:11px}.soft{fill:#666}.mid{text-anchor:middle}.end{text-anchor:end}
.data{fill:#e9f2fc;stroke:#257de0;stroke-width:2;stroke-linejoin:round}
.code{font-family:"DejaVu Sans Mono",ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-size:11.5px}.big{font-size:15px}
@media (prefers-color-scheme:dark){
.card{fill:#191919}.box{fill:#262626;stroke:#474747}.key{fill:#1c2b3b;stroke:#338ced}.slot{fill:#191919;stroke:#474747}.edge{stroke:#474747}
.wire{stroke:#9c9c9c}.tip{fill:#9c9c9c}.bus{stroke:#363636}.chip{stroke:#338ced}.zoom{fill:#338ced;fill-opacity:.07;stroke:#474747}.data{fill:#1c2b3b;stroke:#338ced}
.bar{fill:#338ced}.axis{stroke:#474747}text{fill:#efefef}.soft{fill:#9c9c9c}}
"""


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def find(pattern, path, part=None):
    """The groups of the one place in a file that looks like this.  `part`: only between `namespace` and `end` with this name."""
    text = read(path)
    if part:
        text = text[text.index(f"\nnamespace {part}\n"):text.index(f"\nend {part}\n")]
    m = re.findall(pattern, text)
    if len(m) != 1:
        sys.exit(f"{path}: {len(m)} places look like {pattern!r}, expected one")
    return m[0]


def registers():
    """The first and the last address of each register in docs/REGISTERS.md.  For a register at `+ 8n` they are those of machine 0, and TXF0 and RXF0 stand for the FIFOs of all machines."""
    rows = re.findall(r"(?m)^\| (0x\w\w)(?:\.\.(0x\w\w)| \+ 8n)? \| (\w+)(?:\.\.\d)? \|", read("docs/REGISTERS.md"))
    return {name: (int(first, 16), int(last or first, 16)) for first, last, name in rows}


def uart_frame(d, byte, idle):
    """`uartTxExpected d byte idle`, what the theorem says about TX, as lean/Corollary/Proofs/Uart.lean defines it: the levels clock by clock,
    those of the start bit, the data bits and the stop bit, and the clocks of one bit."""
    path = "lean/Corollary/Proofs/Uart.lean"
    before, more, bit = map(int, find(r"def uartTxExpected \(d : Nat\) \(b : BitVec 8\) \(m : Nat\) : List Bool :=\s+List\.replicate \((\d+) \* d \+ (\d+)\) true "
                                      r"\+\+ frameLevels \((\d+) \* d\) b \+\+ List\.replicate m true\n", path))
    data = int(find(r"def frameLevels \(p : Nat\) \(b : BitVec 8\) : List Bool :=\s+List\.replicate p false \+\+\s+\(List\.range (\d+)\)\.flatMap "
                    r"\(fun i => List\.replicate p \(b\.getLsbD i\)\) \+\+\s+List\.replicate p true\n", path))
    bits = "0" + "".join(str(byte >> i & 1) for i in range(data)) + "1"
    return "1" * (before * d + more) + "".join(v * bit * d for v in bits) + "1" * idle, bits, bit * d


def cells_in(out, name):
    """What `draw` prints about the picture `name`: the clocks of a cell, those of the first one with the program, and the number of payload bits."""
    cell, bits = find(rf"\n{name}: (\d+) clocks per cell and at least 1 more for the first, (\d+) payload bits\n", out)
    return int(cell), int(find(r"\nthe first cell takes (\d+) clocks\n", out)), int(bits)


def assembled(lean, part=None):
    """The instruction words of the program in a file that `draw` has written, and the labels: its lines in Lean, encoded as lean/Corollary/ISA.lean does it."""
    isa = read("lean/Corollary/ISA.lean")
    code = lambda name: {k: int(v) for k, v in re.findall(r"\.(\w+)(?: \.\.)? => (\d)", re.search(rf"(?s)def {name} : .*?\n\n", isa)[0])}
    opcode, cond, dst = code(r"Op\.opcode"), code(r"JmpCond\.toBits"), {"out": code(r"OutDst\.toBits"), "set": code(r"SetDst\.toBits"), "in_": code(r"InSrc\.toBits")}
    side, text = find(r"(?s)sidesetCount := (\d+, sidesetPindirs := \w+)\n +lines :=\n +\[(.*?)\] \}\n", lean, part)
    lines = re.findall(r'\{ (?:label := some "(\w+)", )?stmt := \.(\w+)(.*?)(?:, delay := (\d+))? \}', text)
    labels = {name: at for at, (name, *_) in enumerate(lines) if name}
    if side != "0, sidesetPindirs := false" or len(lines) != text.count("stmt := "):
        sys.exit(f"{lean} has a line that draw.py does not read")
    words = []
    for _, op, args, delay in lines:
        a = re.sub(r"\(Corollary\.\w+\.(\w+)\)", r"\1", args).replace('"', "").split()
        if op == "pull": low = 0x80 | (a[0] == "true") << 6 | (a[1] == "true") << 5
        elif op == "jmp": low = cond[a[0]] << 5 | labels[a[1]]
        elif op in dst: low = dst[op][a[0]] << 5 | int(a[1]) % 32
        elif op == "wait": low = (a[0] == "true") << 7 | code(r"WaitSrc\.toBits")[a[1]] << 5 | int(a[2])
        elif op == "nop": op, low = "mov", 0x42
        else: sys.exit(f"{lean}: draw.py cannot encode {op}")
        words.append(opcode[op] << 13 | int(delay or 0) << 8 | low)
    return words, {at: name for name, at in labels.items()}


class Figure:
    css = ""

    def __init__(self, height, title, desc):
        self.height, self.title, self.desc, self.items = height, title, desc, []

    def text(self, x, y, s, cls=""):
        s = html.escape(str(s), quote=False)
        self.items.append(f'<text class="{cls}" x="{x:g}" y="{y:g}">{s}</text>' if cls else f'<text x="{x:g}" y="{y:g}">{s}</text>')

    def lines(self, x, y, step, rows, cls=""):
        for i, row in enumerate(rows):
            self.text(x, y + i * step, row, cls)

    def box(self, x, y, w, h, cls="box", r=4):
        self.items.append(f'<rect class="{cls}" x="{x:g}" y="{y:g}" width="{w:g}" height="{h:g}" rx="{r:g}"/>')

    def path(self, d, cls="wire"):
        self.items.append(f'<path class="{cls}" d="{d}"/>')

    def arrow(self, x0, y0, x1, y1, both=False):
        """A horizontal or vertical arrow with its head at the second point, or at both ends."""
        dx, dy = (x1 > x0) - (x1 < x0), (y1 > y0) - (y1 < y0)
        self.path(f"M{x0 + 6 * dx * both:g} {y0 + 6 * dy * both:g}L{x1 - 6 * dx:g} {y1 - 6 * dy:g}")
        for x, y, s in [(x1, y1, 1)] + [(x0, y0, -1)] * both:
            bx, by = x - 7 * dx * s, y - 7 * dy * s
            self.path(f"M{x:g} {y:g}L{bx + 4 * dy:g} {by + 4 * dx:g}L{bx - 4 * dy:g} {by - 4 * dx:g}Z", "tip")

    def picture(self, x, y, rows, wide=6.9, tall=12.5):
        """Text in which box-drawing characters make a picture, with each character in a cell of a grid.  Not every font has these characters, or has them as wide as
        its letters, so they are drawn as lines, and every word starts at its own column."""
        across, down = set(), set()                                      # the half cells with a line in them: (row, half column) and (column, half row)
        for r, row in enumerate(rows):
            for m in re.finditer(r"[^\s─│┌┐└┘┬┴]+", row):
                self.text(round(x + wide * m.start(), 1), round(y + tall * r + 10.4, 1), m[0], "code")
            for c, char in enumerate(row):
                across |= {(r, 2 * c + side) for side in (0, 1) if char in ("─┐┘┬┴", "─┌└┬┴")[side]}
                down |= {(c, 2 * r + side) for side in (0, 1) if char in ("│└┘┴", "│┌┐┬")[side]}
        def runs(halves):
            for line, start in sorted(halves):
                if (line, start - 1) not in halves:
                    end = start
                    while (line, end) in halves: end += 1
                    yield line + .5, start / 2, end / 2
        d = "".join(f"M{x + wide * a:.2f} {y + tall * r:.2f}H{x + wide * b:.2f}" for r, a, b in runs(across))
        d += "".join(f"M{x + wide * c:.2f} {y + tall * a:.2f}V{y + tall * b:.2f}" for c, a, b in runs(down))
        self.items.append(f'<path class="wire" stroke-linecap="square" d="{d}"/>')

    def svg(self):
        body = "\n".join(self.items)
        return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {self.height}" width="{W}" height="{self.height}" role="img" '
                f'aria-labelledby="t d">\n<title id="t">{html.escape(self.title)}</title>\n<desc id="d">{html.escape(self.desc)}</desc>\n'
                f'<style>{CSS}{self.css}</style>\n<rect class="card" width="{W}" height="{self.height}" rx="6"/>\n{body}\n</svg>\n')


class Film(Figure):
    """A figure that plays in `seconds`, three times, and then stays.  All of it is there from the first frame on, and its parts take turns: what plays in a part goes pale and then comes back
    piece by piece, while the rest stands still.  The last frame is the same as the first one, and it is what everybody sees who wants less motion, and what is there wherever nothing moves."""
    css = "@media (prefers-reduced-motion:reduce){*{animation:none!important}}\n"
    fade = 0.4                                                           # so many seconds after the beginning of its turn a part is pale

    def __init__(self, height, seconds, title, desc):
        super().__init__(height, title, desc)
        self.seconds, self.names = seconds, {}

    def name(self, kind, frames, more=""):
        """The class for these keyframes, each of them some seconds and a style, and for `more`, which holds without the animation too."""
        frames = "".join(",".join(dict.fromkeys(f"{100 * s / self.seconds:.2f}%" for s in at)) + f"{{{style}}}" for *at, style in frames)
        if frames not in self.names:
            self.names[frames] = name = f"{kind}{len(self.names)}"
            self.css += f"@keyframes {name}{{{frames}}}.{name}{{{more}animation:{name} {self.seconds}s linear 3}}\n"
        return self.names[frames]

    def lit(self, turn, wait):
        """The class for text that goes pale at its turn, and lights up again after it has waited for so many seconds."""
        start = turn + self.fade + wait
        return self.name("lit", [(0, turn, "fill-opacity:1"), (turn + self.fade, start, "fill-opacity:.62"), (start + 0.3, self.seconds, "fill-opacity:1")])

    def typed(self, x, y, turn, wait, step, parts, cls):
        """A line of text whose parts light up one after the other."""
        spans = "".join(f'<tspan class="{self.lit(turn, wait + i * step)}">{html.escape(part)}</tspan>' for i, part in enumerate(parts))
        self.items.append(f'<text class="{cls}" x="{x:g}" y="{y:g}" xml:space="preserve">{spans}</text>')

    def traced(self, points, turn, wait, takes):
        """A line through these points that goes pale at its turn, waits for so many seconds, and takes so many to be drawn again.  Until then there is a pale one in its place."""
        d, start = "M" + "L".join(f"{x:g} {y:g}" for x, y in points), turn + self.fade + wait
        n = f"{sum(abs(a - c) + abs(b - d) for (a, b), (c, d) in zip(points, points[1:])) + 1:.0f}"
        gone, pale, full = (f"stroke-opacity:{o};" for o in (0, 0.5, 1))
        self.path(d, "chip " + self.name("pale", [(0, turn, gone), (turn + self.fade, start + takes, pale), (start + takes + 0.3, self.seconds, gone)], gone))
        self.path(d, "chip " + self.name("line", [(0, turn, full + "stroke-dashoffset:0"), (turn + self.fade, gone + "stroke-dashoffset:0;animation-timing-function:step-end"),
                                                  (start, full + f"stroke-dashoffset:{n}"), (start + takes, self.seconds, full + "stroke-dashoffset:0")], f"stroke-dasharray:{n};"))


PINS_UART_TX = (r"theorem pins_uart_tx \(b : BitVec 8\) : \(onPins \(uartTxW (\d+) b\) (\d+) UartTx\.idleEnv\)\.1\.map \(pinDrive uartTxPin\) =\s+"
                r"List\.replicate (\d+) none \+\+ List\.replicate (\d+) \(some true\) \+\+ \(uartTxExpected (\d+) b (\d+)\)\.map some")


def uart_run():
    """The levels of SCK, MOSI, CS_n and TX in every clock of the recorded run."""
    runs = [line.split() for line in read("docs/figures/data/uart_tx.run").splitlines() if not line.startswith("#")]
    return {name: [r[k] for r in runs for _ in range(int(r[0]))] for k, name in enumerate(["SCK", "MOSI", "CS_n", "TX"], 1)}


def chip():
    """The block diagram: what the top module instantiates and which pad is which GPIO."""
    top, fifo = "src/tt_um_robertboy18_corollary.sv", "src/corollary_fifo.sv"
    machines = int(find(r"localparam integer NSM = (\d+);", top))
    bits, last = map(int, find(r"reg  \[(\d+):0\] imem \[0:(\d+)\];", top))
    flags = int(find(r"reg  \[(\d+):0\]  irq;", top)) + 1
    crc = int(find(r"reg \[(\d+):0\] cfg_crcpoly", top)) + 1
    depth = 2 ** int(find(r"parameter integer DEPTH_LOG2 = (\d+)", fifo))
    width = int(find(r"reg \[(\d+):0\] mem ", fifo)) + 1
    mhz = int(find(r"clock_hz: +(\d+)", "info.yaml")) / 1e6
    tiles = find(r'tiles: "(\w+)"', "info.yaml")
    stages = find(r"reg  \[19:0\] (sync\d(?:, sync\d)*);", top).split(", ")
    for new, old in zip(stages, ["pads"] + stages):
        find(rf"\n +{new} <= {old};", top)
    find(rf"pads_seen = {stages[-1]} \^ in_inv;", top)
    pads = re.findall(r'^  (ui|uo|uio)\[(\d)\]: "(?:GPIO (\d+)|host SPI (\w+))', read("info.yaml"), re.M)
    gpio = {bank: sorted((int(g), int(i)) for b, i, g, _ in pads if b == bank and g) for bank in ("uio", "uo", "ui")}
    spi = [(name, f"{'uo_out' if b == 'uo' else 'ui_in'}[{i}]") for b, i, _, name in pads if name]
    if machines != 3 or len(spi) != 4:
        sys.exit("the block diagram is drawn for three machines and four SPI pins")
    span = {bank: [g for g, _ in pins] for bank, pins in gpio.items()}
    if any(g != list(range(g[0], g[-1] + 1)) for g in (span["uio"] + span["uo"], span["ui"])):
        sys.exit("the GPIOs of info.yaml are not in the order of the block diagram")

    f = Figure(424, "Block diagram of Corollary",
               "Over SPI the host has registers for programs, configuration, FIFOs, interrupt flags and the inversion of pins. "
               f"{machines} state machines share a program memory of {last + 1} words of {bits + 1} bits, {flags} interrupt flags, the output registers and the input synchronizer. "
               f"Each machine has a transmit and a receive FIFO of {depth} words of {width} bits and a CRC unit. The output registers drive GPIO {span['uio'][0]} to {span['uo'][-1]}, "
               f"and the levels of GPIO {span['uio'][0]} to {span['uio'][-1]} and {span['ui'][0]} to {span['ui'][-1]} come in through the synchronizer.")
    f.box(176, 14, 604, 396, "edge", 10)
    f.text(192, 36, f"Corollary, {tiles} tiles, {mhz:g} MHz", "soft")
    # the host and its port
    f.box(16, 130, 76, 200)
    f.text(54, 222, "host", "mid name")
    f.lines(54, 239, 14, ["e.g. on the", "demo board"], "mid small soft")
    f.box(192, 54, 82, 340)
    f.text(233, 192, "SPI port", "mid name")
    f.lines(233, 210, 15, ["registers for", "programs,", "configuration,", "FIFOs, flags", "and inversion"], "mid small soft")
    for i, (name, pad) in enumerate(spi):
        y = 160 + 46 * i
        f.arrow(*((192, y, 92, y) if name == "MISO" else (92, y, 192, y)))
        f.text(134, y - 5, name, "mid small")
        f.text(134, y + 13, pad, "mid small soft")
    # the program memory, and the band that takes instructions to the machines
    f.path("M409 80V362", "bus")
    f.box(310, 54, 262, 44)
    f.text(441, 73, "program memory, shared", "mid name")
    f.text(441, 89, f"{last + 1} words of {bits + 1} bits", "mid small soft")
    f.arrow(274, 76, 310, 76)
    f.text(419, 111, "instructions", "small soft")
    # the machines
    for m in range(machines):
        y = 116 + 95 * m
        f.box(432, y, 140, 84, "key")
        f.text(502, y + 21, f"state machine {m}", "mid name")
        f.text(502, y + 38, "X, Y, ISR, OSR, divider", "mid small soft")
        f.box(452, y + 50, 100, 24, "slot", 3)
        f.text(502, y + 66, f"CRC unit, {crc} bits", "mid small")
        f.arrow(409, y + 42, 432, y + 42)
        for name, dy in (("TX", 6), ("RX", 50)):
            f.box(310, y + dy, 78, 26, "slot", 3)
            f.text(316, y + dy + 17, name, "small")
            for k in range(depth):
                f.box(336 + 12 * k, y + dy + 6, 12, 14, "box", 0)
            a, b = (274, 310) if name == "TX" else (310, 274)
            f.arrow(a, y + dy + 13, b, y + dy + 13)
            a, b = (388, 432) if name == "TX" else (432, 388)
            f.arrow(a, y + dy + 13, b, y + dy + 13)
        f.arrow(572, y + 42, 618, y + 42, both=True)
    f.text(349, 404, f"FIFOs, {depth} words of {width} bits", "mid small soft")
    # what the machines share on the side of the pins
    f.box(618, 54, 146, 340)
    f.text(691, 82, f"{flags} interrupt flags", "mid name")
    f.path("M630 100H752", "axis")
    f.text(691, 168, "output registers", "mid name")
    f.lines(691, 185, 15, ["level, direction,", "inversion"], "mid small soft")
    f.path("M630 268H752", "axis")
    f.text(691, 318, "input synchronizer", "mid name")
    f.lines(691, 335, 15, [f"{NUMBERS[len(stages)]} flip-flops,", "inversion"], "mid small soft")
    f.path("M826 226V306", "axis")
    for bank, pad, y, way, arrows in (("uo", "uo_out", 142, "out", [(142, 1)]), ("uio", "uio", 268, "both ways", [(232, 1), (300, 0)]), ("ui", "ui_in", 362, "in", [(362, 0)])):
        (g0, i0), (g1, i1) = gpio[bank][0], gpio[bank][-1]
        for at, out in arrows:
            f.arrow(*((764, at, 822, at) if out else (822, at, 764, at)))
        f.text(834, y - 2, f"GPIO {g0} to {g1}")
        f.text(834, y + 14, f"{pad}[{i0}..{i1}], {way}", "small soft")
    return f


def proof_chain():
    """From the Verilog to the wire, and what has to be trusted for each step."""
    certificates = int(find(r"other than those three and the (\d+) that `bv_decide` adds", "docs/RESULTS.md"))
    outputs, signals = find(r"(\d+) of its (\d+) output signals are the model's in every clock", "docs/RTL_PROOF.md")
    files = len(list((ROOT / "src").glob("*.sv")))
    boxes = [("Verilog", [f"the {files} files in src/", "that make the chip"]), ("netlists in Lean", ["bit vectors, with one", "definition for each cell"]),
             ("Lean model", ["one clock of the chip", "as a function"]), ("protocol theorem", ["a program on the model,", "e.g. for every byte"]), ("the wire", [])]
    steps = [("read by Yosys", "tools/rtl/regen.sh", ["Yosys's reading of the", "Verilog, and Z3, which", "checks the translation"]),
             ("proved equal, once", "full_run_reset, session_run", ["Lean's kernel, and", "compiled code that checks", f"{certificates} SAT certificates in all"]),
             ("run in Lean's kernel", "lean/Corollary/Lanes", ["Lean's kernel"]), ("follows", "onPins_run", ["nothing more"])]
    f = Figure(318, "From the Verilog to the wire",
               f"Yosys reads the Verilog and a script writes its netlists as Lean definitions, which Z3 checks. A theorem says that from reset and for every input they "
               f"are equal to the Lean model on {outputs} of {signals} output signals in every clock, with the register operations that the SPI port decodes. "
               f"Another one says what a host reads on MISO, for one exact SPI waveform and for sessions without a single read of GPIO_IN: with one such read in a session, "
               f"it says nothing about the session's other reads either. Lean's kernel runs each program on the model and proves what it does. "
               f"What it does on the wire follows. The steps trust Yosys, Z3, Lean's kernel and compiled code that checks {certificates} SAT certificates in all.")
    w, gap = 150, 44
    left = [17 + i * (w + gap) for i in range(len(boxes))]
    for x, (name, more) in zip(left, boxes):
        f.box(x, 66, w, 74, "key" if name == "the wire" else "box")
        f.text(x + w / 2, 89, name, "mid name")
        f.lines(x + w / 2, 107, 15, more, "mid small soft")
    # the frame of the recorded run, bit by bit, with an idle bit on each side
    tx, cell = uart_run()["TX"], 10
    _, bits, bit = uart_frame(int(find(PINS_UART_TX, "lean/Rtl/PinsUart.lean")[0]), 0, 0)
    levels = [int(tx[k]) for k in range(tx.index("0") - bit // 2, tx.index("0") + (len(bits) + 1) * bit, bit)]
    x, d = left[-1] + w / 2 - cell * len(levels) / 2, ""
    for i, v in enumerate(levels):
        d += f"{'V' if i else f'M{x:g} '}{124 - 20 * v}H{x + cell * (i + 1):g}"
    f.path(d, "chip")
    for x, (what, where, trust) in zip(left, steps):
        m = x + w + gap / 2
        f.text(m, 28, what, "mid")
        f.text(m, 46, where, "mid small soft")
        f.arrow(x + w + 4, 103, x + w + gap - 4, 103, both=what.startswith("proved"))
        f.path(f"M{m:g} 118V172", "axis")
        f.text(m, 190, "trusts", "mid small soft")
        f.lines(m, 208, 17, trust, "mid")
    f.lines(left[0], 274, 16, [f"full_run_reset is about {outputs} of the {signals} output signals, for every input, with the register operations that the SPI port decodes.",
                               f"session_run is about MISO, the {signals}th, for one exact SPI waveform and for sessions without a single read of GPIO_IN.",
                               "With one such read in a session, it says nothing about the session's other reads either."], "small soft")
    return f


def uart_pins():
    """One run of `pins_uart_tx`, as the SystemVerilog ran in Icarus.  Upper part: the whole run from reset.  Lower part: the last clocks."""
    lane = uart_run()
    n = len(lane["TX"])
    # what the host writes: a frame begins where CS_n falls, and its bits are on MOSI where SCK rises
    starts = [k for k in range(n) if lane["CS_n"][k] == "0" and (k == 0 or lane["CS_n"][k - 1] == "1")]
    writes = []
    for a, b in zip(starts, starts[1:] + [n]):
        bits = "".join(lane["MOSI"][k] for k in range(a, b) if lane["SCK"][k] == "1" and lane["SCK"][k - 1] == "0")
        writes.append((int(bits[1:8], 2), int(bits[8:], 2)))
    names, at = {"INSTR_MEM": "program word", "CTRL": "enable", "TXF0": "byte", "SMn_ADDR": "start address", "SMn_INSTR": "init instruction"}, registers()
    def kind(a):
        return next((what for name, what in names.items() if at[name][0] <= a <= at[name][1]), "configuration register")
    groups = []
    for a, _ in writes:
        if groups and groups[-1][0] == kind(a): groups[-1][1] += 1
        else: groups.append([kind(a), 1])
    sent = [w for a, w in writes if kind(a) == "byte"]
    if len(sent) != 1 or [w for a, w in writes if kind(a) == "program word"] != json.loads(read("firmware/uart_tx.json"))["words"]:
        sys.exit("data/uart_tx.run does not load firmware/uart_tx.json and send one byte")
    byte = sent[0]
    # the theorem says the same about TX, clock by clock
    d, rest, off, high, d2, idle = map(int, find(PINS_UART_TX, "lean/Rtl/PinsUart.lean"))
    frame, bits, bit = uart_frame(d2, byte, idle)
    if d != d2 or "".join(lane["TX"]) != "z" * off + "1" * high + frame or n != starts[-1] + (starts[1] - starts[0]) + rest:
        sys.exit("data/uart_tx.run is not what pins_uart_tx says")
    first = lane["TX"].index("0")

    f = Figure(410, f"{len(writes)} register writes on the SPI pins, then the UART frame of 0x{byte:02X} on TX",
               f"A simulated run of {n:,} clocks from reset. CS_n frames {len(writes)} writes: " + ", ".join(f"{c} {k}{'s' * (c > 1)}" for k, c in groups)
               + f". The chip does not drive TX for the first {off:,} clocks. Then TX is high until clock {first:,}, and carries the start bit, "
               f"the bits of 0x{byte:02X} from the lowest, and the stop bit, {bit} clocks each.")
    X0, X1, H = 78, 944, 22

    def wave(name, a, b, y, cls):
        x = lambda k: X0 + (k - a) * (X1 - X0) / (b - a)
        level, d = {"1": 0, "z": H / 2, "0": H}, ""
        for k in range(a, b):
            if k == a: d = f"M{x(k):.1f} {y + level[lane[name][k]]:g}"
            elif lane[name][k] != lane[name][k - 1]: d += f"H{x(k):.1f}V{y + level[lane[name][k]]:g}"
        f.text(X0 - 10, y + 16, name, "end")
        f.path(d + f"H{x(b):.1f}", cls)

    def ticks(a, b, step, y):
        for k in range((a + step - 1) // step * step, b + 1, step):
            x = X0 + (k - a) * (X1 - X0) / (b - a)
            f.path(f"M{x:.1f} {y}v5", "axis")
            f.text(round(x, 1), y + 18, f"{k:,}", "mid small soft")

    f.text(X0, 20, "Clocks from reset. The host drives CS_n, SCK and MOSI (grey), the chip drives TX (blue).", "soft")
    whole = lambda k: X0 + k * (X1 - X0) / n
    wave("CS_n", 0, n, 34, "wire")
    f.text(X0 - 10, 88, "writes", "end")
    k = 0
    for name, c in groups:
        a, b = whole(starts[k]) + 1, whole((starts + [starts[-1] + starts[1]])[k + c]) - 1
        f.box(round(a, 1), 70, round(b - a, 1), 28, "box", 3)
        rows = [f"{c} {name}s"] if c > 1 else name.split()
        f.lines(round((a + b) / 2, 1), 88 - 5.5 * (len(rows) - 1), 11, rows, "mid small")
        k += c
    wave("TX", 0, n, 114, "chip thin")
    f.text(whole(off / 2), 119, f"not driven for {off:,} clocks", "mid small soft")
    ticks(0, n, 500, 148)
    A, B = first - 54, n
    last = lambda k: X0 + (k - A) * (X1 - X0) / (B - A)
    f.path(f"M{whole(A):.1f} 108V174L{X0} 204V382H{X1}V204L{whole(B):.1f} 174V108Z", "zoom")
    for i, t in enumerate(["start"] + list(bits[1:-1]) + ["stop", ""]):
        x = last(first + bit * i)
        f.path(f"M{x:.1f} 316V350", "axis")
        if t: f.text(round(last(first + bit * i + bit // 2), 1), 362, t, "mid soft")
    for j, name in enumerate(["CS_n", "SCK", "MOSI"]):
        wave(name, A, B, 214 + 34 * j, "wire")
    wave("TX", A, B, 322, "chip")
    ticks(A, B, 20, 384)
    return f


def drawing():
    """A picture as text, the program that `draw prove` found for it, and what the theorem in the file that it wrote says."""
    out = "docs/figures/data/lin_header.txt"
    cell, longer, bits = cells_in(out, "lin_header")
    pin, name, cells = find(r"\n  out  (\d+)  (\w+) +(\S+)\n", out)
    listing = re.findall(r"(?m)^(\d\d) ([0-9a-f]{4})  (?:(\w+:))? +(.+)$", read(out))
    words, room = find(r"(\d+) of (\d+) words, on machine 0", out)
    runs, power, payloads = find(r"checked: (\d+) runs in one cover 2\^(\d+) = (\d+) combinations", out)
    source = "tools/draw/pictures/lin_header.txt"
    about = find(r"# LIN: (a break of \d+ bits, the sync byte 0x\w+ and an identifier) with its two parity bits", source)
    lean = "docs/figures/data/lin_header.lean"
    included = find(r'def source : String := include_str "([^"]+)"', lean)
    unit, row = find(r"\{ unit := (\d+)\n +rows := \[\n +⟨\.drives, " + pin + r", \[[^\]]*\], \[([^\]]*)\]⟩\] \}", lean)
    lead = find(r"def choice : Choice :=\n +\{ lead := (\d+),", lean)
    find(r"theorem (on_pins) : Says source \[choice\] fun l => ∀ x ∈ l, x\.OnPins \(loadW 0 image\) :=", lean)
    back, whole = find(r"theorem frames : Says source \[choice\] fun l => ∀ x ∈ l, x\.Repeats \(loadW 0 image\) (\d+) 1 (\d+) :=", lean)
    apart = find(r"theorem arrivals_apart .*\n +\(\(arrivals k xs\)\.map \(·\.1\)\)\.getD i 0 \+ (\d+) ≤", "lean/Wave/Stream.lean")
    clocks = int(unit) * len(cells) + int(lead)
    if ((HERE / "data" / included).resolve() != (ROOT / source).resolve() or re.findall("'(.)'", row) != list(cells) or cells not in read(source)
            or len(listing) != int(words) or bits != int(power) or int(unit) != cell or int(unit) + int(lead) != longer
            or f"after {back} clocks, and with words that are sent over SPI once the machine is on the next frame begins after {apart} at the earliest; {whole} of the {clocks} clocks of the picture are over" not in read(out)):
        sys.exit("data/lin_header.lean, data/lin_header.txt and the picture do not belong together")
    if int(whole) != clocks:
        sys.exit("the figure says that the next frame cuts nothing off, and the theorem in data/lin_header.lean does not")
    if "\n\n" + pio2corollary.listing(*assembled(lean)) + "\n\n" not in read(out):
        sys.exit("the listing in data/lin_header.txt is not the program in data/lin_header.lean")
    if "axiom check under Wave" not in read(out):
        sys.exit("Lean has not checked data/lin_header.lean")

    f = Figure(476, "A drawing, the program for it, and the theorem",
               f"The drawing is one line of text, {cells}, {about}. The planner finds a program of {words} instructions. "
               f"The theorem says that the netlists of the Verilog show the drawing for each of the {payloads} payloads, if the other inputs are high. "
               f"Another one says that any number of words with such payloads, sent once the machine is on, give it again and again, if the other inputs are high and no word is lost, "
               f"each time all {clocks} clocks if the session goes on for that long.")
    # the picture, one character per cell, and the waveform under it
    f.text(16, 28, "a drawing", "name")
    f.text(96, 28, f"LIN: {about}. One character is {unit} clocks, the first one {int(unit) + int(lead)}.", "soft")
    X, C = 112, 20.8
    f.text(16, 62, f"out {pin} {name}", "code big")
    d, top, low = "", 80, 104
    for i, c in enumerate(cells):
        x = X + i * C
        f.text(round(x + C / 2, 1), 62, c, "code big mid")
        if c in "-_":
            y = top if c == "-" else low
            before = cells[i - 1] if i else None
            d += f"H{x:.1f}V{y}H{x + C:.1f}" if before and before in "-_" else f"M{x:.1f} {y}H{x + C:.1f}"
        else:
            f.path(f"M{x:.1f} {(top + low) / 2}l3 -12h{C - 6:.1f}l3 12l-3 12h-{C - 6:.1f}Z", "data")
    f.path(d, "chip")
    f.arrow(200, 116, 200, 146)
    f.text(210, 135, "the planner looks for a program", "small soft")
    f.arrow(640, 116, 640, 146)
    f.text(650, 135, "the statement is about the same file", "small soft")
    # the program
    f.box(16, 148, 368, 312)
    f.text(32, 172, "a program", "name")
    f.text(368, 172, f"{words} of {room} words", "end soft")
    for i, (at, word, label, op) in enumerate(listing):
        y = 199 + 17 * i
        f.text(32, y, at, "code soft")
        f.text(60, y, word, "code soft")
        f.text(104, y, label, "code")
        f.text(168, y, op, "code")
    f.arrow(386, 286, 430, 286)
    # what the theorem says
    f.box(432, 148, 512, 312, "key")
    f.text(448, 172, "a theorem", "name")
    f.text(928, 172, "checked by Lean", "end soft")
    f.text(448, 200, "on_pins", "code")
    f.lines(448, 221, 18, ["From reset, the host loads this program over the SPI pins, sends a",
                           "word and switches the machine on. From then on the netlists of src/", f"show the drawing for all {payloads} values of its letters, if the other", "inputs are high."])
    f.lines(448, 303, 18, [f"{runs} runs of the model decide all {payloads}: one with every letter 0, and", "one for each letter. Every other run is an XOR of these."])
    f.text(448, 350, "frames", "code")
    f.lines(448, 371, 18, ["Once the machine is on, the host may send any number of such words at", "any times. If none is lost, and the other inputs are high, each gives",
                           f"the whole drawing, all {clocks} clocks, if the session goes on for that", f"long. Over SPI the next frame begins {apart} clocks later at the earliest,",
                           f"so it cuts nothing off. In between the pin is {'high' if cells[0] == '-' else 'low'}."])
    return f


def film():
    """The drawing of the README, its program, its theorem, and three words on the wire and at the other end.  They play one after the other."""
    out, lean, source = "docs/figures/data/lin_header.txt", "docs/figures/data/lin_header.lean", "tools/draw/pictures/lin_header.txt"
    cell, pin, name, cells = find(r"(?m)^cell (\d+)\nout +(\d+) (\w+) (\S+)$", source)
    unit, lead = int(cell), int(find(r"def choice : Choice :=\n +\{ lead := (\d+),", lean))
    listing = pio2corollary.listing(*assembled(lean))
    if f"\n  out  {pin}  {name}    {cells}\n\n{listing}\n\n" not in read(out) or "axiom check under Wave" not in read(out):
        sys.exit("data/lin_header.lean, data/lin_header.txt and the drawing do not belong together")
    payloads = find(r"checked: \d+ runs in one cover 2\^\d+ = (\d+) combinations", out)
    find(r"theorem (on_pins) : Says source \[choice\] fun l => ∀ x ∈ l, x\.OnPins \(loadW 0 image\) :=", lean)
    other, theorem = "docs/figures/data/lin_header_link.txt", "docs/figures/data/lin_header_link.lean"
    letters = [c for c in cells if c not in "-_"]
    got = find(r"\nthe other one gets +(\S{32})\n", other)
    find(r"theorem (arrives) : Says source \[choice\] fun l => ∀ x ∈ l, x\.Arrives \(loadW 0 Sender\.image\) \(loadW 0 Listener\.image\) \d+ received :=", theorem)
    top = 31 - got.index(letters[-1])                                    # the highest bit of the byte in the word of the second chip
    if (letters != [chr(97 + i) for i in range(8)] or got.strip("_") != "".join(reversed(letters)) or f'def received : List (Nat → Level) := [.ofText "{got}"]' not in read(theorem)
            or f"\n  out  {pin}  {name}    {cells}\n" not in read(other) or cells_in(other, "lin_header")[:2] != (unit, unit + lead) or "axiom check under Wave" not in read(other)):
        sys.exit("the drawing is not one byte with a program for each end")
    # an identifier of LIN with its two parity bits, as the host has to send it
    bit = lambda v, i: v >> i & 1
    bytes_ = [i | (bit(i, 0) ^ bit(i, 1) ^ bit(i, 2) ^ bit(i, 4)) << 6 | (1 ^ bit(i, 1) ^ bit(i, 3) ^ bit(i, 4) ^ bit(i, 5)) << 7 for i in (0x3C, 0x3D, 0x10)]

    f = Film(530, 12, "Draw a waveform, and the chip plays it, with a proof",
             f"The file lin_header.txt has the header of a LIN frame as one line of text, {cells}. A character is {unit} clocks, and the first one {unit + lead}. A tool finds a program of "
             f"{len(listing.splitlines())} instructions for it, and a theorem in Lean says that with this program the pins of the Verilog show the drawing for each of the {payloads} values of its letters, if the "
             f"other inputs are high. Below it are the waveforms for {', '.join(f'0x{b:02X}' for b in bytes_)}: the drawing with the bits of these bytes in it, as the theorem says. A second chip, with the program for "
             f"the other end of the same drawing, has each byte in bits {top} to {top - 7} of the word that it receives, and that is another theorem.")
    typing, finding, proving, playing = 0.8, 2.3, 3.9, 5.5               # when the turn of the drawing, the program, the theorem and the waveforms comes, in seconds
    f.text(24, 32, "1. Draw a waveform", "name")
    f.lines(24, 51, 15, [f"A character is {unit} clocks, the first one {unit + lead},", "- is high, _ is low, and a letter", "is a bit from the host."], "small soft")
    f.box(330, 14, 606, 66, "slot")
    f.text(346, 40, f"cell {cell}", "code big " + f.lit(typing, 0))
    f.typed(346, 64, typing, 0.1, 0.09, [f"out {pin} {name} "] + re.findall(r".{1,3}", cells), "code big")

    f.box(24, 96, 384, 238)
    f.text(40, 119, "2. A tool finds a program", "name")
    f.text(392, 119, "draw prove", "code end")
    for i, line in enumerate(listing.splitlines()):
        f.items.append(f'<text class="code {f.lit(finding, 0.1 * i)}" x="40" y="{143 + 14.6 * i:g}" xml:space="preserve">{html.escape(line)}</text>')
    f.arrow(410, 215, 446, 215)
    f.box(448, 96, 488, 238, "key")
    f.text(464, 119, "3. Lean proves that the chip plays it", "name")
    says = ["From reset, with this program loaded over the SPI pins,", "the pins of the Verilog show the drawing,", f"for each of the {payloads} values of its letters, if the other inputs are high.", "Nobody has to trust the tool that found the program."]
    for i, line in enumerate(says):
        f.text(464, 150 + 20 * i + 12 * (i == 3), line, f.lit(proving, 0.22 * i))
    f.text(464, 266, "theorem on_pins : Says source [choice] fun l =>", "code " + f.lit(proving, 0.9))
    f.text(492, 283, "∀ x ∈ l, x.OnPins (loadW 0 image)", "code " + f.lit(proving, 0.9))
    f.text(464, 314, "accepted by Lean", "name " + f.lit(proving, 1.15))

    x0, scale = 118, 2.2                                                 # so many pixels are a clock
    edge = lambda i: round(x0 + scale * (unit * i + lead * (i > 0)), 1)   # where character i begins: the first one is longer than the others
    f.text(24, 366, "4. The chip plays it", "name")
    f.text(24, 383, "a byte from the host", "small soft")
    f.text(24, 516, "The waveforms are the drawing with the bits of these bytes in it, as the theorem says.", "small soft")
    f.text(936, 366, "5. A second chip listens", "name end")
    f.text(936, 383, f"received byte, RX[{top}:{top - 7}]", "small soft end")
    f.text(936, 516, "That every bit arrives is another theorem.", "small soft end")
    first = cells.index("a")
    for i, c in enumerate(letters):
        f.text(round((edge(first + i) + edge(first + i + 1)) / 2, 1), 392, c, "code mid soft")
    for k, b in enumerate(bytes_):
        y, wait = 400 + 36 * k, 1.5 * k
        points = []
        for i, c in enumerate(cells):
            level = y + (0 if (bit(b, ord(c) - 97) if c not in "-_" else c == "-") else 20)
            points += [(edge(i), level), (edge(i + 1), level)]
        f.text(24, y + 15, f"0x{b:02X}", "code big " + f.lit(playing, wait))
        f.arrow(x0 - 48, y + 10, x0 - 12, y + 10)
        f.traced(points, playing, wait + 0.1, 1.3)
        f.arrow(round(edge(len(cells)) + 12, 1), y + 10, round(edge(len(cells)) + 48, 1), y + 10)
        f.text(936, y + 15, f"0x{b:02X}", "code big end " + f.lit(playing, wait + 1.4))
    return f


def two_chips():
    """A picture in a test of Jane Street's, its first frame as a drawing, and the two programs and the theorem that `draw link` writes for it."""
    page, source = "tools/draw/LINK.md", "tools/draw/hardcaml/wire/txrx_6n1.txt"
    lean, out = "docs/figures/data/txrx_6n1_link.lean", "docs/figures/data/txrx_6n1_link.txt"
    picture = find(r"(?s)```\n(│txd .*?)\n```", page).splitlines()
    cell, longer, bits = cells_in(out, "txrx_6n1")
    pin, name, cells = find(r"\n  out  (\d+)  (\w+) +(\S+)\n", out)
    parts = re.findall(r"(?m)^the (sender|listener)\n((?:\d\d [0-9a-f]{4}  .*\n)+)", read(out))
    sent, got = find(r"one host sends +(\S{32})\nthe other one gets +(\S{32})\n", out)
    included = find(r'def source : String := include_str "([^"]+)"', lean)
    unit, row = find(r"\{ unit := (\d+)\n +rows := \[\n +⟨\.drives, " + pin + r", \[[^\]]*\], \[([^\]]*)\]⟩\] \}", lean)
    lead = int(find(r"def choice : Choice :=\n +\{ lead := (\d+),", lean))
    find(r"theorem (arrives) : Says source \[choice\] fun l => ∀ x ∈ l, x\.Arrives \(loadW 0 Sender\.image\) \(loadW 0 Listener\.image\) \d+ received :=", lean)
    if ((HERE / "data" / included).resolve() != (ROOT / source).resolve() or re.findall("'(.)'", row) != list(cells) or f"cell {cell}\nout {pin} {name} {cells}\n" not in read(source)
            or int(unit) != cell or cell + lead != longer or [p for p, _ in parts] != ["sender", "listener"] or bits != len(set(cells) - set("-_")) or "axiom check under Wave" not in read(out)):
        sys.exit("data/txrx_6n1_link.lean, data/txrx_6n1_link.txt and the drawing do not belong together")
    for (who, text) in parts:
        if pio2corollary.listing(*assembled(lean, who.capitalize())) != text.rstrip("\n"):
            sys.exit(f"the {who} in data/txrx_6n1_link.txt is not the program in data/txrx_6n1_link.lean")
    for what in (sent, got):
        if f'"{what}"' not in read(lean):
            sys.exit(f"{what} is not in data/txrx_6n1_link.lean")
    # the first frame of the picture has the levels of the drawing, from the clock after the reset on
    high, low = (line.split("││")[1] for line in picture[:2])
    wide = 4                                                             # characters for each clock in this picture
    printed = "".join("-" if high[k * wide + 2] == "─" else "_" for k in range(1, len(cells)))
    if any(c in "-_" and c != p for c, p in zip(cells, printed)) or any((high[k * wide + 2] == "─") == (low[k * wide + 2] == "─") for k in range(1, len(cells))):
        sys.exit("the drawing is not the first frame of the picture in LINK.md")

    letters = sorted(set(cells) - set("-_"))
    f = Figure(452, "A picture from a test of Jane Street's, and two chips that do it",
               f"The picture is text in the source of a test. Its first frame as a drawing is {cells}, with a letter for each bit of the data. `draw link` finds a program of "
               f"{len(parts[0][1].splitlines())} instructions for the chip that sends it and one of {len(parts[1][1].splitlines())} for the chip that listens. The theorem says that with two copies of the Verilog, "
               f"joined by this wire, the listener gets every bit that the sender's host has sent, for all {2 ** bits} values of the letters and however much later the sender is switched on.")
    f.text(16, 28, "a picture in one of Jane Street's tests", "name")
    f.text(272, 28, "text in the source file: their UART transmitter drives their receiver", "soft")
    f.picture(16, 40, picture)
    f.text(668, 28, "its first frame as a drawing", "name")
    f.text(668, 56, f"cell {cell}", "code big")
    f.text(668, 78, f"out {pin} {name} {cells}", "code big")
    f.text(668, 98, f"{letters[0]} to {letters[-1]} are the bits of the data", "small soft")
    f.path("M794 106V126H166")
    f.arrow(166, 126, 166, 150)
    f.arrow(794, 126, 794, 150)
    f.text(480, 142, "draw link looks for a program for each end", "mid small soft")
    # the two chips and the wire between them
    top, tall = 152, 158
    for x, (who, text), title in ((16, parts[0], "one chip sends it"), (644, parts[1], "another one listens")):
        f.box(x, top, 300, tall)
        f.text(x + 16, top + 24, title, "name")
        for i, line in enumerate(text.splitlines()):
            at, word, label, op = re.fullmatch(r"(\d\d) ([0-9a-f]{4})  (?:(\w+:))? +(.+)", line).groups()
            y = top + 48 + 17 * i
            for dx, what, cls in ((16, at, "code soft"), (44, word, "code soft"), (88, label, "code"), (152, op, "code")):
                if what: f.text(x + dx, y, what, cls)
    X, C, up, down = 340, 25.4, top + 62, top + 90
    f.text(480, top + 34, f"GPIO {pin} to GPIO {pin}", "mid soft")
    d = ""
    for i, c in enumerate(cells):
        x = X + i * C
        if c in "-_":
            y, before = up if c == "-" else down, cells[i - 1] if i else None
            d += f"H{x:.1f}V{y}H{x + C:.1f}" if before and before in "-_" else f"M{x:.1f} {y}H{x + C:.1f}"
        else:
            f.path(f"M{x:.1f} {(up + down) / 2}l3 -14h{C - 6:.1f}l3 14l-3 14h-{C - 6:.1f}Z", "data")
            f.text(round(x + C / 2, 1), (up + down) / 2 + 5, c, "code big mid")
    f.path(d, "chip")
    f.arrow(318, top + 118, 642, top + 118)
    f.text(480, top + 136, "one wire with a pull-up", "mid small soft")
    # what the theorem says
    y = top + tall + 14
    f.box(16, y, 928, 114, "key")
    f.text(32, y + 24, "a theorem", "name")
    f.text(928, y + 24, "checked by Lean", "end soft")
    f.lines(32, y + 46, 18, ["Join two copies of the Verilog by this wire. Each host loads its program over the SPI pins and switches its chip on, the listener first. Then for",
                             f"each of the {2 ** bits} values of the letters, and however much later the sender starts, every bit that the one host has sent is in what the other chip has received."])
    f.text(32, y + 98, f"one host sends  {sent}", "code")
    f.text(500, y + 98, f"the other one gets  {got}", "code")
    return f


def two_clocks():
    """How far the clocks of two chips may differ: the range in the theorem, and where a simulation with two clocks has its first wrong word."""
    page, table = "tools/draw/LINK.md", "tools/draw/links_simulated.tsv"
    rows = list(csv.DictReader(read(table).splitlines(), delimiter="\t"))
    percent = lambda text: float(text.removesuffix(" %"))
    kinds = {"dshot600": "DShot600", "lin_header": "LIN", "manchester": "Manchester", "tx_7e1": "UART with parity", "ws2812": "WS2812"}
    if any(r[k] != "0" for r in rows for k in ("wrong_slower", "wrong_faster", "wrong_changing")):
        sys.exit(f"{table} has a wrong word inside the range of a theorem")
    rounds = sum(3 * int(r["rounds"]) for r in rows)
    rows.sort(key=lambda r: -percent(r["theorem"]))
    best, worst = rows[0], rows[-1]
    step, top = 24, 74
    end = top + step * len(rows)
    f = Figure(end + 48, "How far the clocks of two chips may differ",
               f"For {len(rows)} drawings, how much slower or faster the sender's clock may be than the listener's. In Lean it is proved that every bit arrives, if the listener is switched on at least "
               f"one of its clocks before the sender, and the sender before its first edge: up to {best['theorem']} for "
               f"{best['name']} and up to {worst['theorem']} for {worst['name']}. In a simulation with two clocks no word is wrong in {rounds} rounds inside of these ranges, and the first wrong "
               f"word comes outside of them: at {best['first_wrong_slower']} with a slower sender and {best['first_wrong_faster']} with a faster one for {best['name']}, and at "
               f"{worst['first_wrong_slower']} and {worst['first_wrong_faster']} for {worst['name']}.")
    mid, scale = 600, 27
    f.box(24, 20, 26, 10, "bar", 3)
    f.text(58, 29, "proved in Lean: every bit arrives, whatever the clocks do in this range")
    f.box(496, 16, 2, 18, "tip", 0)
    f.text(506, 29, "simulated with two clocks: the first wrong word")
    f.text(936, top - 12, "proved", "end small soft")
    for x in range(-10, 11, 5):
        f.path(f"M{mid + x * scale} {top - 6}V{end}", "axis")
        f.text(mid + x * scale, end + 16, f"{x:+} %" if x else "the same speed", "mid small soft")
    f.text(mid, end + 34, "the speed of the sender's clock, compared with the listener's", "mid small soft")
    for i, r in enumerate(rows):
        y, reach = top + step * i, percent(r["theorem"]) * scale
        bits = find(rf"\| \[`{r['name']}`\]\([^)]*\)[^|]*\| (\d+) \|", page)
        f.text(24, y + 13, r["name"], "code")
        f.text(120, y + 13, f"{kinds.get(r['name'], 'UART')}, {bits} bits", "soft")
        f.box(round(mid - reach, 1), y + 4, round(2 * reach, 1), 10, "bar", 3)
        for sign, key in (-1, "first_wrong_slower"), (1, "first_wrong_faster"):
            if r[key]:
                f.box(round(mid + sign * percent(r[key]) * scale - 1, 1), y, 2, 18, "tip", 0)
        f.text(936, y + 13, r["theorem"], "end")
    return f


def pio_corpus():
    """What became of other people's PIO programs."""
    rows, theorems = (list(csv.DictReader(read(f"tools/pio_random/{name}.tsv").splitlines(), delimiter="\t", quoting=csv.QUOTE_NONE)) for name in ("results", "theorems"))
    files = len(read("tools/pio_random/files.tsv").splitlines()) - 1
    clocks = int(find(r'"--clocks", type=int, default=(\d+)', "tools/pio_random/compare.py"))
    pins, values = find(r"Compared: those (\w+) pins, (X, Y, ISR, OSR) and the\s+level of the RX FIFO in every clock, and the received words\.", "tools/pio_random/compare.py")
    errors = find(r"Version [\d.]+ of the emulator has (\w+) errors in", "tools/pio_random/README.md")
    joined = find(r"\n\* (\w+) ask for joined FIFOs, ", "tools/pio_random/README.md")
    warned = int(find(r"\n\* (\d+) get a warning about a GPIO from 20 to 31, ", "tools/pio_random/README.md"))
    loads = [r for r in rows if r["loads"] == "yes"]
    newer = sum("RP2350" in r["loads"] for r in rows)
    judged = [r for r in loads if not r["equal"].startswith("not judged")]
    equal = [r for r in judged if r["equal"] == "yes"]
    published = [r for r in judged if r["equal, emulator as published"] == "yes"]
    moves = [r for r in judged if r["moves a pin"] == "yes"]
    proved = [r for r in theorems if not r["theorem"].startswith("none: ")]
    steady = [r for r in proved if r["theorem"] == "the run has to be steady"]
    if len(theorems) != len(loads) or {r["theorem"] for r in proved} != {"no condition on the run", "the run has to be steady"}:
        sys.exit("tools/pio_random/theorems.tsv is not about the programs that are accepted, or names a condition that draw.py does not know")
    bars = [(f"distinct programs in {files:,} files", "picked at random from GitHub", len(rows), ""),
            ("accepted, instruction words unchanged", "by tools/pio2corollary.py", len(loads), f"{newer} of the other {len(rows) - len(loads)} need an RP2350"),
            ("can run next to an RP2040 emulator", "one run each, on the Verilog", len(judged), f"an output pin moves in {len(moves)}; the other {len(loads) - len(judged)} were not run"),
            ("equal to the emulator", "in everything compared, see below", len(equal), f"with {errors} errors in the emulator corrected; {len(published)} as published"),
            ("with a theorem, checked by Lean", "the pins do what the datasheet says", len(proved), f"for {len(steady)} a condition on the run")]
    f = Figure(346, "Other people's PIO programs on Corollary",
               f"Of {len(rows):,} distinct programs in {files:,} PIO files picked at random from GitHub, {len(loads):,} are accepted with their instruction words unchanged. In {joined.lower()} "
               f"of these a directive that joins FIFOs is dropped, and {warned} get a warning about a GPIO above 19 in the configuration of the conversion. That says that the chip has the "
               f"instructions of these programs, not that they do their job on it. {len(judged)} of them can run next to an "
               f"RP2040 emulator, and each of these ran once, for {clocks} clocks. In {len(equal)} of these runs {pins} output pins, {values} and the level of the RX FIFO are the same in every "
               f"clock, and so are the received words ({len(published)} with the emulator as published). An output pin moves in {len(moves)} of them. For {len(proved):,} of the accepted programs "
               f"there is a theorem that the chip does on its pins what the RP2040's datasheet says, for {len(steady)} of these if both see the same level on a pin whenever the program looks at it. Autopull and autopush are off in all of this.")
    x0, scale = 260, 430 / len(rows)
    for i, (name, more, n, note) in enumerate(bars):
        y, w = 18 + 46 * i, n * scale
        f.text(x0 - 12, y + (10 if more else 17), name, "end")
        if more:
            f.text(x0 - 12, y + 25, more, "end small soft")
        f.path(f"M{x0} {y}H{x0 + w - 4:.1f}q4 0 4 4V{y + 18}q0 4 -4 4H{x0}Z", "bar")
        f.text(round(x0 + w + 8, 1), y + 16, f"{n:,}", "name")
        if note:
            f.text(round(x0 + w + 54, 1), y + 16, note, "small soft")
    f.path(f"M{x0} 10V240", "axis")
    f.lines(x0, 261, 17, ["Accepted: the chip has the instructions of the program. That doesn't say that the program does its job on it.",
                          f"{joined} lose a directive that joins FIFOs, and {warned} get a warning about a GPIO above 19 in the conversion's configuration.",
                          f"Compared: {pins} output pins, {values} and the level of the RX FIFO in each of {clocks} clocks, and the received words.",
                          "The PIO's automatic FIFO transfers, autopull and autopush, are off in the runs and in the theorems.",
                          "The condition: whenever the program looks at a pin, the chip and the RP2040 see the same level there."], "small soft")
    return f


FIGURES = {f.__name__: f for f in (film, uart_pins, chip, proof_chain, drawing, two_chips, two_clocks, pio_corpus)}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("names", nargs="*", metavar="NAME", help=", ".join(FIGURES))
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    differ = []
    for name in args.names or FIGURES:
        svg, path = FIGURES[name]().svg(), HERE / f"{name}.svg"
        if not args.check:
            path.write_text(svg, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != svg:
            differ.append(path.name)
    if differ:
        sys.exit("differs from what draw.py draws: " + ", ".join(differ))


if __name__ == "__main__":
    main()
