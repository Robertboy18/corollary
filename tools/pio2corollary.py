#!/usr/bin/env python3
r"""Convert a PIO program to Corollary firmware.

    tools/pio2corollary.py uart_tx.pio --pin tx=0 --out-pins tx 1 --sideset-pins tx \
        --set-pins tx 1 --init "set pins, 1" --init "set pindirs, 1" -o uart_tx.json
    tools/pio2corollary.py --check some.pio  # can Corollary run the programs of this file?

PIO is the part of the RP2040 (the chip of the Raspberry Pi Pico) with small programmable machines
that drive pins. Corollary keeps its instruction words, so a program's words are loaded unchanged.
pioasm, the assembler of the pico-sdk (2.3.0 or later), gives us the words, the wrap bounds (where
the loop of the program ends and where it goes on) and the directives `.side_set`, `.in`, `.out`,
`.set`, `.mov_status`, `.clock_div` and `.origin`.

Everything else a `.pio` file leaves to the C code next to it: which pins there are, the shift
directions, the thresholds, the pin for JMP, the instructions before the start, inverted pins. Here
these are options on the command line, and they have the names of the calls in the pico-sdk that
they stand for. What you leave out is as in the default configuration of the pico-sdk: no pins for
OUT, SET and side-set, shifts to the right, no autopush and no autopull.

The result has the fields of `firmware/*.json`. Two of them, `origin` and `relocatable`, say at
which addresses the program can be. `Corollary.load` in `host/corollary_host.py` loads it.

These programs are refused, and the reason is printed:

* programs with something that only the RP2350 has (PIO version 1): `mov pindirs`, `wait jmppin`,
  `irq prev`, `irq next`, `mov rxfifo[]`, `mov osr, rxfifo[]`, `wait gpio` above 31 (a word of 17
  bits), the `.fifo` modes `txput`, `txget` and `putget`, `.mov_status irq`, or an `.in` pin count
  below 32
* programs with a word that the RP2040 reserves. One of these is `in status`, which pioasm accepts.
  Each of them does something fixed on Corollary (`docs/ISA.md`), but a PIO program can't rely on
  that.
* programs with a fraction in the clock divider, a `.mov_status` level above 7, or more than five
  side-set bits
* programs with an `.origin` other than 0. All images are built at address 0, and the loader moves
  them.

Two things only get a note: `.fifo tx` and `.fifo rx`, because Corollary's FIFOs can't be joined and
have four words each way, and GPIO 20 to 31, which don't exist.

What this tool doesn't check is timing. A converted program has the same words, and that's no proof
that it runs the same. The list of differences from the RP2040 is in `docs/ISA.md`, under
"Compatibility with the RP2040 PIO" (an integer clock divider, corner cases of autopull and
autopush, 20 GPIOs). The theorems in `lean/Pio` say for which programs and configurations the two do
the same.

Corollary also has a CRC unit, which isn't part of PIO. Its settings (`--crc-poly`, `--crc-in`,
`--crc-out`, `--crc-right`) can be added to any program. pioasm has no names for the two
instructions that read and write the CRC register, but a program of version 0 can have them as
`.word`: `mov crc, <src>` is `.word (0xa060 | src)`, and `mov <dst>, crc` is
`.word (0xa004 | (dst << 5))`, with the register codes of `docs/ISA.md`. In the listing they are
written as `mov` with the register `crc`.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile


class Unsupported(ValueError):
    """The program or its configuration needs something that Corollary doesn't have."""


# ---- register words (docs/ISA.md "State machine configuration", lean/Corollary/Config.lean) ----

def _field(name, value, bits):
    """The value, if it fits in this number of bits."""
    if not 0 <= value < 1 << bits:
        raise Unsupported("%s = %d does not fit in %d bits" % (name, value, bits))
    return value


def execctrl(wrap_bottom, wrap_top, jmp_pin=0, side_en=False, side_pindir=False,
             status_sel=False, status_n=0):
    """The register SMn_EXECCTRL, as `ExecCtrl.toWord` in Lean: the wrap bounds, the pin for JMP,
    the two options for side-set, and what `mov x, status` looks at."""
    return (_field("wrap target", wrap_bottom, 5) | _field("wrap", wrap_top, 5) << 5
            | _field("jump pin", jmp_pin, 5) << 10 | bool(side_en) << 15
            | bool(side_pindir) << 16 | bool(status_sel) << 17
            | _field("status level", status_n, 3) << 18)


def _thresh(name, n):
    """A threshold from 1 to 32 in five bits. 32 is stored as 0."""
    if not 1 <= n <= 32:
        raise Unsupported("%s threshold %d is not in 1..32" % (name, n))
    return n % 32


def shiftctrl(autopush=False, autopull=False, in_right=True, out_right=True, push_thresh=32,
              pull_thresh=32, crc_in=False, crc_out=False, crc_right=False):
    """The register SMn_SHIFTCTRL, as `ShiftCtrl.toWord` in Lean: autopush, autopull, the shift
    directions, the two thresholds and the CRC options."""
    return (bool(autopush) | bool(autopull) << 1 | bool(in_right) << 2 | bool(out_right) << 3
            | _thresh("push", push_thresh) << 4 | _thresh("pull", pull_thresh) << 9
            | bool(crc_in) << 14 | bool(crc_out) << 15 | bool(crc_right) << 16)


def pinctrl(out_base=0, set_base=0, sideset_base=0, in_base=0, out_count=0, set_count=0,
            sideset_count=0):
    """The register SMn_PINCTRL, as `PinCtrl.toWord` in Lean: the first pin of each group and how
    many there are. `sideset_count` doesn't include the enable bit of an optional side-set
    (SIDESET_COUNT of the RP2040 does)."""
    if out_count > 32:
        raise Unsupported("out pin count %d is above 32" % out_count)
    if set_count > 5:
        raise Unsupported("set pin count %d is above 5" % set_count)
    if sideset_count > 5:
        raise Unsupported("%d side-set bits; Corollary has at most 5" % sideset_count)
    return (_field("out base", out_base, 5) | _field("set base", set_base, 5) << 5
            | _field("side-set base", sideset_base, 5) << 10 | _field("in base", in_base, 5) << 15
            | _field("out count", out_count, 6) << 20 | _field("set count", set_count, 3) << 26
            | _field("side-set count", sideset_count, 3) << 29)


# ---- instruction words (lean/Corollary/ISA.lean, lean/Corollary/Asm.lean) ----

_JMP = ["", "!x", "x--", "!y", "y--", "x!=y", "pin", "!osre"]
_WAIT = ["gpio", "pin", "irq", "?"]
_IN = ["pins", "x", "y", "null", "?4", "?5", "isr", "osr"]
_OUT = ["pins", "x", "y", "null", "pindirs", "pc", "isr", "exec"]
_MOV_DST = ["pins", "x", "y", "crc", "exec", "pc", "isr", "osr"]
_MOV_SRC = ["pins", "x", "y", "null", "crc", "status", "isr", "osr"]
_MOV_OP = ["", "!", "::", "?"]
_SET = ["pins", "x", "y", "?", "pindirs", "?", "?", "?"]


def uses_crc(word):
    """Is this a `mov` to or from Corollary's CRC register (destination 3 or source 4)?"""
    return word >> 13 == 5 and ((word >> 5) & 7 == 3 or word & 7 == 4)


def unsupported(word, version=0):
    """Why this instruction word is refused, or None if it isn't. We refuse the words that only the
    RP2350 has, and those that the RP2040 reserves. `version` is the PIO version of the program."""
    if not 0 <= word <= 0xFFFF:
        return "not a 16 bit word (pioasm prints 17 bits for the RP2350's `wait gpio` above 31)"
    op, f75, low = word >> 13, (word >> 5) & 7, word & 31
    if op == 1:
        if (word >> 5) & 3 == 3:
            return "wait jmppin (RP2350); source 3 does nothing on Corollary"
        if (word >> 5) & 3 == 2 and low & 0x08:
            return "wait irq prev/next (RP2350); Corollary has one block of eight flags"
    elif op == 2 and f75 == 5:
        return "in status: pioasm accepts it, but the RP2040 reserves source 5; Corollary shifts in zeros"
    elif op == 2 and f75 == 4:
        return "reserved `in` source 4"
    elif op == 4 and low:
        return "mov rxfifo[]/mov osr, rxfifo[] (RP2350); Corollary's FIFOs have no random access"
    elif op == 5:
        if (word >> 3) & 3 == 3:
            return "reserved `mov` operation 3"
        if f75 == 3 and version >= 1:
            return "mov pindirs (RP2350); on Corollary this encoding writes the CRC register"
    elif op == 6:
        if word & 0x80:
            return "reserved `irq` bit 7"
        if low & 0x08:
            return "irq prev/next (RP2350); Corollary has one block of eight flags"
    elif op == 7 and f75 in (3, 5, 6, 7):
        return "reserved `set` destination %d" % f75
    return None


def relocatable(words):
    """False if the program takes a value of the program counter from data (`out pc`, `mov pc`).
    Such a value is an absolute address, so the program only runs at the address that it was written
    for."""
    return not any((w >> 13 == 3 or w >> 13 == 5) and (w >> 5) & 7 == 5 for w in words)


def statement(word, labels=None):
    """The instruction without its delay and side-set, written like `Stmt.text` in
    lean/Corollary/Asm.lean writes it, reserved fields included. `labels` maps addresses to names,
    for the targets of jumps."""
    op, f75, low = word >> 13, (word >> 5) & 7, word & 31
    count = low or 32
    if op == 0:
        target = (labels or {}).get(low, str(low))
        return ("jmp %s %s" % (_JMP[f75], target)).replace("  ", " ")
    if op == 1:
        return "wait %d %s %d" % (word >> 7 & 1, _WAIT[(word >> 5) & 3], low)
    if op == 2:
        return "in %s, %d" % (_IN[f75], count)
    if op == 3:
        return "out %s, %d" % (_OUT[f75], count)
    if op == 4:
        name, cond = ("pull", " ifempty") if word & 0x80 else ("push", " iffull")
        return name + (cond if word & 0x40 else "") + ("" if word & 0x20 else " noblock")
    if op == 5:
        if word & 0xFF == 0x42:
            return "nop"
        return "mov %s, %s%s" % (_MOV_DST[f75], _MOV_OP[(word >> 3) & 3], _MOV_SRC[word & 7])
    if op == 6:
        return "irq%s%s %d%s" % (" clear" if word & 0x40 else "", " wait" if word & 0x20 else "",
                                 low & 7, " rel" if low & 0x10 else "")
    return "set %s, %d" % (_SET[f75], low)


def listing(words, labels=None, sideset_count=0, sideset_opt=False):
    """The listing of a program in the format of `Asm.listing`: address, word, label, instruction,
    side-set value and delay. `sideset_count` doesn't include the enable bit of an optional
    side-set."""
    labels = labels or {}
    delay_bits = (4 if sideset_opt else 5) - sideset_count
    rows = []
    for addr, word in enumerate(words):
        ds = (word >> 8) & 31
        side = (ds & (15 if sideset_opt else 31)) >> delay_bits
        delay = ds & ((1 << delay_bits) - 1)
        has_side = ds >> 4 if sideset_opt else sideset_count > 0
        label = labels[addr] + ":" if addr in labels else ""
        rows.append("%02d %04x  %s%s%s%s" % (
            addr, word, label.ljust(12), statement(word, labels),
            " side %d" % side if has_side else "", " [%d]" % delay if delay else ""))
    return "\n".join(rows)


# ---- pioasm ----

def find_pioasm(path=None):
    """Where pioasm is: `path`, $PIOASM, tools/build/pioasm/pioasm (tools/build_pioasm.sh puts it
    there) or the one on the PATH, whichever exists first. None if there is none."""
    here = os.path.dirname(os.path.abspath(__file__))
    for candidate in (path, os.environ.get("PIOASM"),
                      os.path.join(here, "build", "pioasm", "pioasm"), shutil.which("pioasm")):
        if candidate and os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    return None


def run_pioasm(pioasm, source):
    """What `pioasm -o json source` prints."""
    done = subprocess.run([pioasm, "-o", "json", source], stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, universal_newlines=True)
    if done.returncode != 0 or not done.stdout.strip():
        raise Unsupported("pioasm failed on %s:\n%s" % (source, done.stderr.strip()))
    return done.stdout


def assemble_lines(pioasm, lines):
    """The words of a few instructions in the syntax of pioasm (for `--init`)."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "init.pio")
        with open(path, "w") as f:
            f.write(".program init\n" + "\n".join(lines) + "\n")
        program = json.loads(run_pioasm(pioasm, path))["programs"][0]
    return [int(i["hex"], 16) for i in program["instructions"]]


_INSTR = re.compile(r"(jmp|wait|in|out|push|pull|mov|irq|set|nop|\.word)\b", re.I)
_LABEL = re.compile(r"(?:public\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*:(?!:)", re.I)
# What pioasm's lexer skips, whichever starts first: a comment to the end of the line, a C
# comment, or a code block, which runs from `% name {` to a line that begins with `%}`.
_SKIPPED = re.compile(r";[^\n]*|//[^\n]*|/\*.*?\*/|%[ \t]*[^%\n]+\{.*?^%\}[ \t]*$", re.S | re.M)


def scan_labels(text):
    """The labels of each program in a `.pio` source: {program: (labels, number of instructions)},
    where `labels` is a list of (name, address) in the order of the source. pioasm only prints the
    public labels. We want the others for the listing and for `--entry`, but never for the words,
    and `checked_labels` drops them if they don't agree with pioasm."""
    programs, current = {}, None
    for line in _SKIPPED.sub(" ", text).splitlines():
        line = line.strip()
        start = re.match(r"\.program\s+(\w+)", line, re.I)
        if start:
            current = programs.setdefault(start.group(1), [[], 0])
            continue
        if current is None:
            continue
        label = _LABEL.match(line)
        if label:
            current[0].append((label.group(1), current[1]))
            line = line[label.end():].strip()
        if _INSTR.match(line):
            current[1] += 1
    return {name: (labels, count) for name, (labels, count) in programs.items()}


def select(asm, name=None):
    """The program called `name` in pioasm's output, or the only one there if `name` is None."""
    programs = asm["programs"]
    names = [p["name"] for p in programs]
    if name is None and len(programs) == 1:
        return programs[0]
    for program in programs:
        if program["name"] == name:
            return program
    raise Unsupported("choose a program with -p: %s" % ", ".join(names))


# ---- conversion ----

#: The pins that can be inverted, for each of the three kinds, and what to say about the others.
_OE_INV = (frozenset(range(8)), "only GPIO 0..7 have an output enable")
_OUT_INV = (frozenset(range(15)), "only GPIO 0..14 are outputs")
_IN_INV = (frozenset(range(8)) | frozenset(range(15, 20)),
           "programs read only GPIO 0..7 and 15..19 from the pads")

#: The fields of a program in pioasm's output that `convert` reads. The directives and the PIO
#: version are only there since pico-sdk 2.3.0, and without them we can't check a program.
_FIELDS = ("pioVersion", "wrapTarget", "wrap", "origin", "in", "out", "setCount", "sideset",
           "movStatus", "fifoConfig", "clockDiv", "instructions")


def convert(program, labels=None, name=None, clkdiv=None, out_pins=None, set_pins=None,
            sideset_pins=0, in_pins=0, jmp_pin=0, out_shift=None, in_shift=None,
            mov_status=None, entry=0, init=(), init_set_pins=None, pins=None, oe_inv=(),
            out_inv=(), in_inv=(), crc_poly=0, crc_in=False, crc_out=False, crc_right=False,
            notes=None):
    """The firmware image of one program in pioasm's output, as a dict with the fields of
    firmware/*.json.

    `labels` is a list of (name, address) from `scan_labels`. `out_pins` and `set_pins` are (first
    pin, count). `out_shift` and `in_shift` are (to the right, automatic, threshold). If they are
    None, the `.out` and `.in` directives of the program decide, and without a directive it's right,
    manual and 32. `mov_status` is ("tx" or "rx", level). `entry` is an address or a label. `init`
    has the words of the instructions that run before the start, with `init_set_pins` as the pins of
    SET if it's given. `pins` gives names to GPIOs, and every argument that is a pin can be such a
    name. `oe_inv`, `out_inv` and `in_inv` are lists of the GPIOs to invert.

    What the user should know is added to `notes`. If Corollary can't run the program, this raises
    `Unsupported` with the reasons.
    """
    notes = [] if notes is None else notes
    pins = dict(pins or {})
    missing = [key for key in _FIELDS if key not in program]
    if missing:
        raise Unsupported("pioasm's output has no %s: use the pioasm of pico-sdk 2.3.0 or "
                          "later (tools/build_pioasm.sh)" % ", ".join(missing))
    version = program["pioVersion"]
    words = [int(i["hex"], 16) for i in program["instructions"]]
    problems = []

    def gpio(p):
        """The number of a pin, which can be given by its name."""
        p = pins.get(p, p)
        if not isinstance(p, int):
            raise Unsupported("unknown pin %r" % (p,))
        return _field("pin", p, 5)

    if not 1 <= len(words) <= 32:
        problems.append("%d instructions; the program memory holds 32" % len(words))
    for addr, word in enumerate(words):
        why = unsupported(word, version)
        if why:
            problems.append("address %d, word %04x: %s" % (addr, word, why))
        elif uses_crc(word):
            notes.append("address %d, word %04x reads or writes Corollary's CRC register" % (addr, word))

    origin = program["origin"]
    if origin > 0:
        problems.append(".origin %d: images are built at address 0" % origin)
    fifo = program["fifoConfig"]
    if fifo in ("PIO_FIFO_JOIN_TX", "PIO_FIFO_JOIN_RX"):
        notes.append("%s ignored: Corollary's FIFOs do not join, four words each way" % fifo)
    elif fifo:
        problems.append("%s (RP2350): Corollary's FIFOs have no random access" % fifo)

    div = program["clockDiv"] or {"int": 1, "frac": 0}
    if clkdiv is None:
        if div["frac"]:
            problems.append(".clock_div with a fraction; Corollary's divider is an integer")
        clkdiv = div["int"]
    if not 1 <= clkdiv <= 65535:
        problems.append("clock divider %d is not in 1..65535" % clkdiv)

    status = program["movStatus"]
    if mov_status is None and status:
        kinds = {"STATUS_TX_LESSTHAN": "tx", "STATUS_RX_LESSTHAN": "rx"}
        if status["type"] not in kinds:
            problems.append(".mov_status irq (RP2350): Corollary's status is a FIFO level")
        else:
            mov_status = (kinds[status["type"]], status["n"])
    status_sel, status_n = (mov_status[0] == "rx", mov_status[1]) if mov_status else (False, 0)
    if status_n > 7:
        problems.append("status level %d; Corollary's STATUS_N has three bits" % status_n)

    def shift(directive, given, auto_key):
        """(to the right, automatic, threshold) for one direction: what the caller gives, or else
        the directive, or else the default."""
        if given is not None:
            return given
        if directive:
            return (directive["right"], directive[auto_key], directive["threshold"])
        return (True, False, 32)

    din, dout = program["in"], program["out"]
    if din and din["pinCount"] != 32:
        problems.append(".in %d (RP2350): Corollary reads all 32 pin positions" % din["pinCount"])
    in_right, autopush, push_thresh = shift(din, in_shift, "autopush")
    out_right, autopull, pull_thresh = shift(dout, out_shift, "autopull")

    side = program["sideset"] or {"size": 0, "optional": False, "pindirs": False}
    side_count = side["size"] - (1 if side["optional"] else 0)
    out_base, out_count = out_pins if out_pins else (0, dout["pinCount"] if dout else 0)
    set_base, set_count = set_pins if set_pins else (0, program["setCount"] or 0)

    known = dict(labels or ())
    for label, addr in (program.get("publicLabels") or {}).items():
        known.setdefault(label, addr)
    entry = _value(entry) if isinstance(entry, str) else entry
    if isinstance(entry, str):
        if entry not in known:
            problems.append("unknown entry label %s" % entry)
        entry = known.get(entry, 0)
    if not 0 <= entry < max(len(words), 1):
        problems.append("entry %d is outside the program" % entry)

    init = list(init)
    for word in init:
        why = unsupported(word, version)
        if why:
            problems.append("init word %04x: %s" % (word, why))
        if word & 0x1F00:
            problems.append("init word %04x has a delay or side-set; INSTR ignores both" % word)

    def mask(pin_list, inversion, what):
        """The register with a 1 for each of these pins."""
        allowed, why = inversion
        value = 0
        for p in pin_list:
            p = gpio(p)
            if p not in allowed:
                problems.append("%s of GPIO %d: %s" % (what, p, why))
            else:
                value |= 1 << p
        return value

    oe_mask = mask(oe_inv, _OE_INV, "output enable inversion")
    out_mask = mask(out_inv, _OUT_INV, "output inversion")
    in_mask = mask(in_inv, _IN_INV, "input inversion")

    def pin_word(set_group):
        """SMn_PINCTRL with these pins for SET."""
        return pinctrl(gpio(out_base), gpio(set_group[0]), gpio(sideset_pins), gpio(in_pins),
                       out_count, set_group[1], side_count)

    if problems:
        raise Unsupported("\n".join(problems))

    def group(base, count):
        """The pins of a group. After GPIO 31 comes GPIO 0."""
        return [(gpio(base) + i) % 32 for i in range(count)]

    used = group(out_base, out_count) + group(sideset_pins, side_count) + [gpio(jmp_pin)]
    for set_group in (set_base, set_count), init_set_pins or (0, 0):
        used += group(*set_group)
    for word in words:
        if word >> 13 == 1 and (word >> 5) & 3 < 2:   # wait gpio, wait pin
            used.append(((gpio(in_pins) if word & 0x20 else 0) + (word & 31)) % 32)
        elif word & 0xE0E0 == 0x4000 or word & 0xE007 == 0xA000:   # in pins, mov from pins
            used.append(gpio(in_pins))
    absent = sorted({p for p in used if p >= 20})
    if absent:
        notes.append("GPIO %s: GPIO 20..31 do not exist; they read zero and ignore writes"
                     % ", ".join(str(p) for p in absent))
    by_addr = {}
    for label, addr in labels or ():
        by_addr.setdefault(addr, label)
    return {
        "name": name or program["name"],
        "words": words,
        "config": {
            "clkdiv": clkdiv,
            "execctrl": execctrl(program["wrapTarget"], program["wrap"], gpio(jmp_pin),
                                 side["optional"], side["pindirs"], status_sel, status_n),
            "shiftctrl": shiftctrl(autopush, autopull, in_right, out_right, push_thresh,
                                   pull_thresh, crc_in, crc_out, crc_right),
            "pinctrl": pin_word((set_base, set_count)),
            "crcpoly": _field("CRC polynomial", crc_poly, 32),
        },
        "init": init,
        "init_pinctrl": pin_word(init_set_pins) if init_set_pins else None,
        "oe_inv": oe_mask,
        "out_inv": out_mask,
        "in_inv": in_mask,
        "entry": entry,
        "pins": {k: gpio(v) for k, v in pins.items()},
        "wrap": [program["wrapTarget"], program["wrap"]],
        "origin": 0,
        "relocatable": origin < 0 and relocatable(words),
        "listing": listing(words, by_addr, side_count, side["optional"]),
    }


def checked_labels(source_text, program, notes):
    """The labels of `program`, read from its source. If the source doesn't agree with pioasm about
    the number of instructions or a public label, it's only the public ones, with a note."""
    labels, count = scan_labels(source_text).get(program["name"], ([], -1))
    public = program.get("publicLabels") or {}
    if count != len(program["instructions"]) or any(
            dict(labels).get(k) != v for k, v in public.items()):
        notes.append("label scan disagrees with pioasm; the listing has no label names")
        return sorted(public.items(), key=lambda kv: kv[1])
    return labels


def dumps(image):
    """The image as `corollary emit` writes it: one line, with sorted keys and without spaces."""
    return json.dumps(image, sort_keys=True, separators=(",", ":")) + "\n"


def _int(text):
    """A number as Python writes it, such as 12 or 0x1f."""
    return int(text, 0)


def _value(text):
    """The number that is written here, or the text as it is if it's something else (the name of a
    pin, a label, an instruction)."""
    try:
        return int(text, 0)
    except ValueError:
        return text


def _pin_list(text):
    """A list of pins with commas in between."""
    return [_value(p) for p in text.split(",") if p]


def parser():
    """The command line."""
    ap = argparse.ArgumentParser(
        description="Turn a PIO program (.pio, assembled by pioasm) into a Corollary firmware JSON.",
        epilog="Pins are GPIO numbers 0..19 (0..7 uio, 8..14 uo_out[1..7], 15..19 ui_in[3..7]) "
               "or names given with --pin.")
    ap.add_argument("source", help=".pio source file")
    ap.add_argument("-p", "--program", help="program name, when the file has several")
    ap.add_argument("-o", "--output", help="output file (default: standard output)")
    ap.add_argument("--name", help="name of the firmware (default: the program name)")
    ap.add_argument("--check", action="store_true",
                    help="only report, for each program of the file, whether Corollary has "
                         "everything it uses; no image is written")
    ap.add_argument("--pioasm", help="pioasm binary (default: $PIOASM, tools/build, PATH)")
    ap.add_argument("--asm-json", help="use this `pioasm -o json` output instead of running pioasm")
    ap.add_argument("--clkdiv", type=_int, help="integer clock divider (sm_config_set_clkdiv)")
    ap.add_argument("--out-pins", nargs=2, metavar=("BASE", "COUNT"),
                    help="pins of `out pins`, `out pindirs`, `mov pins` (sm_config_set_out_pins)")
    ap.add_argument("--set-pins", nargs=2, metavar=("BASE", "COUNT"),
                    help="pins of `set pins`, `set pindirs` (sm_config_set_set_pins)")
    ap.add_argument("--sideset-pins", metavar="BASE", default="0",
                    help="first side-set pin (sm_config_set_sideset_pins)")
    ap.add_argument("--in-pins", metavar="BASE", default="0",
                    help="first pin of `in pins`, `wait pin` (sm_config_set_in_pins)")
    ap.add_argument("--jmp-pin", metavar="PIN", default="0",
                    help="pin of `jmp pin` (sm_config_set_jmp_pin)")
    for which, auto in (("out", "autopull"), ("in", "autopush")):
        ap.add_argument("--%s-shift" % which, nargs=3, metavar=("DIR", "AUTO", "THRESHOLD"),
                        help="left|right, auto|manual (%s), threshold 1..32 "
                             "(sm_config_set_%s_shift; default: the .%s directive, else "
                             "right manual 32)" % (auto, which, which))
    ap.add_argument("--mov-status", nargs=2, metavar=("FIFO", "N"),
                    help="tx|rx and level: `mov x, status` is all ones while that FIFO holds "
                         "fewer than N words (sm_config_set_mov_status)")
    ap.add_argument("--entry", default="0", help="label or address the machine starts at "
                    "(the initial_pc of pio_sm_init; default 0, the first instruction)")
    ap.add_argument("--init", action="append", default=[], metavar="INSTR",
                    help="instruction run before the start, pioasm syntax or a word; repeat "
                         "(pio_sm_exec, pio_sm_set_pins, pio_sm_set_pindirs)")
    ap.add_argument("--init-set-pins", nargs=2, metavar=("BASE", "COUNT"),
                    help="SET pin group in effect while the --init instructions run")
    ap.add_argument("--pin", action="append", default=[], metavar="NAME=GPIO",
                    help="name a GPIO; repeat")
    ap.add_argument("--oe-inv", type=_pin_list, default=[], metavar="PINS",
                    help="comma separated GPIOs whose output enable is inverted, for open "
                         "drain buses (gpio_set_oeover)")
    ap.add_argument("--out-inv", type=_pin_list, default=[], metavar="PINS",
                    help="GPIOs whose driven level is inverted (gpio_set_outover)")
    ap.add_argument("--in-inv", type=_pin_list, default=[], metavar="PINS",
                    help="GPIOs whose input level is inverted (gpio_set_inover)")
    ap.add_argument("--crc-poly", type=_int, default=0, help="Corollary only: CRC polynomial")
    ap.add_argument("--crc-in", action="store_true",
                    help="Corollary only: every one bit `in` clocks the CRC register")
    ap.add_argument("--crc-out", action="store_true",
                    help="Corollary only: every one bit `out` clocks the CRC register")
    ap.add_argument("--crc-right", action="store_true",
                    help="Corollary only: the CRC register shifts right (reflected CRCs)")
    return ap


def options(args, init_words):
    """The arguments of `convert`, from those on the command line."""
    def group(pair):
        """(first pin, count), or None."""
        return (_value(pair[0]), _int(pair[1])) if pair else None

    def shift(triple, which):
        """(to the right, automatic, threshold), or None."""
        if not triple:
            return None
        direction, auto, threshold = (t.lower() for t in triple)
        if direction not in ("left", "right") or auto not in ("auto", "manual"):
            raise Unsupported("--%s-shift takes left|right, auto|manual and a threshold" % which)
        return (direction == "right", auto == "auto", _int(threshold))

    pins = {}
    for item in args.pin:
        pin_name, _, number = item.partition("=")
        pins[pin_name] = _int(number)
    status = None
    if args.mov_status:
        if args.mov_status[0].lower() not in ("tx", "rx"):
            raise Unsupported("--mov-status takes tx|rx and a level")
        status = (args.mov_status[0].lower(), _int(args.mov_status[1]))
    return dict(
        name=args.name, clkdiv=args.clkdiv, out_pins=group(args.out_pins),
        set_pins=group(args.set_pins), sideset_pins=_value(args.sideset_pins),
        in_pins=_value(args.in_pins), jmp_pin=_value(args.jmp_pin),
        out_shift=shift(args.out_shift, "out"), in_shift=shift(args.in_shift, "in"),
        mov_status=status, entry=args.entry, init=init_words,
        init_set_pins=group(args.init_set_pins), pins=pins, oe_inv=args.oe_inv,
        out_inv=args.out_inv, in_inv=args.in_inv, crc_poly=args.crc_poly, crc_in=args.crc_in,
        crc_out=args.crc_out, crc_right=args.crc_right)


def check(asm, name=None):
    """Print one line for each program, or only for `name`: its size and `ok`, or what it needs that
    Corollary doesn't have. Returns 0 if all of them can be converted, else 2."""
    code = 0
    for program in [select(asm, name)] if name else asm["programs"]:
        notes = []
        try:
            convert(program, notes=notes)
            verdict = "ok" + "".join("; note: " + n for n in notes)
        except Unsupported as err:
            code, verdict = 2, "; ".join(str(err).splitlines())
        print("%s (%d words): %s" % (program["name"], len(program["instructions"]), verdict))
    return code


def main(argv=None):
    """Do what the command line says. Returns the exit code: 0, or 2 if the program is refused."""
    args = parser().parse_args(argv)
    notes = []
    try:
        pioasm = find_pioasm(args.pioasm)
        if args.asm_json:
            with open(args.asm_json) as f:
                asm = json.load(f)
        elif pioasm:
            asm = json.loads(run_pioasm(pioasm, args.source))
        else:
            raise Unsupported("no pioasm: run tools/build_pioasm.sh, set $PIOASM, or pass "
                              "--pioasm or --asm-json")
        if args.check:
            return check(asm, args.program)
        program = select(asm, args.program)
        with open(args.source) as f:
            labels = checked_labels(f.read(), program, notes)
        init_text = [i for i in args.init if not isinstance(_value(i), int)]
        if init_text and not pioasm:
            raise Unsupported("--init with instruction text needs pioasm; give words instead")
        assembled = iter(assemble_lines(pioasm, init_text) if init_text else [])
        init_words = [next(assembled) if i in init_text else _int(i) for i in args.init]
        image = convert(program, labels, notes=notes, **options(args, init_words))
        if args.entry == "0" and (program.get("publicLabels") or {}):
            notes.append("starts at address 0; public labels: %s (see --entry)" % ", ".join(
                "%s=%d" % kv for kv in sorted(program["publicLabels"].items())))
    except (Unsupported, OSError, ValueError) as err:
        for line in str(err).splitlines():
            print("pio2corollary: %s" % line, file=sys.stderr)
        return 2
    for note in notes:
        print("pio2corollary: note: %s" % note, file=sys.stderr)
    if args.output:
        with open(args.output, "w") as f:
            f.write(dumps(image))
    else:
        sys.stdout.write(dumps(image))
    return 0


if __name__ == "__main__":
    sys.exit(main())
