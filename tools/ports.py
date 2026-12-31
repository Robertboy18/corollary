#!/usr/bin/env python3
"""Do the ported programs match the original pioasm words?

Eleven of Corollary's programs are ports of PIO programs from pico-examples and Pico-PIO-USB. This
file has the one table of them (`PORTS`): where each one comes from, the program in Lean, and the
configuration that the C code next to the `.pio` file sets up on an RP2040. Everything else is made
from this table:

    python3 tools/ports.py pioasm    # assemble the originals again: writes tools/pio/isa.pio and
                                     # tools/pio/pioasm/*.json
    python3 tools/ports.py lean      # write the generated tables in lean/Corollary/Proofs/Pioasm.lean
    python3 tools/ports.py table     # the comparison: program, pioasm's words, Corollary's words

`tools/pio/` has the original sources, unchanged (`SOURCES` has the commit and the git hash of
each), and `tools/pio/pioasm/` has what `pioasm -o json` prints for them. So the tests don't need
pioasm. If it's there (tools/build_pioasm.sh), they also check that it still prints exactly that.

This script also writes `isa.pio`, with 1,499 instructions that pioasm accepts for PIO version 0:
every value of the operands without side-set and delay, and `nop` with every side-set value and
delay. `lean/Corollary/Proofs/Pioasm.lean` builds the same programs with Corollary's assembler and
proves that the words are equal.
"""

import hashlib
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pio2corollary  # noqa: E402

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
PIO = os.path.join(TOOLS, "pio")
LEAN = os.path.join(ROOT, "lean", "Corollary", "Proofs", "Pioasm.lean")

#: The pioasm that has assembled these files: the commit of the pico-sdk, and the version it prints.
PICO_SDK = ("https://github.com/raspberrypi/pico-sdk", "079c6f39023649b154152db30f1d781e884879bc")
PIOASM_VERSION = "2.3.1"

_EXAMPLES = "https://github.com/raspberrypi/pico-examples"
_EXAMPLES_REV = "0d62f75bafc2c8120d3276c3343d1a9195e909e9"
_USB = "https://github.com/sekigon-gonnoc/Pico-PIO-USB"
_USB_REV = "b186e36bea0f3bcc2ee94ca1fa81e7f71281443a"

#: For each file under tools/pio: the repository, the commit, the path there, and git's hash of it.
#: ws2812.pio is the one of the tag sdk-1.5.1, whose delays T1, T2 and T3 are 2, 5 and 3, as in our
#: program. The original has had 3, 3 and 4 since commit 51982de (2024-05-02).
SOURCES = {
    "pico-examples/uart_tx.pio": (_EXAMPLES, _EXAMPLES_REV, "pio/uart_tx/uart_tx.pio",
                                  "05faa4f3ee849e9f44711f38ec979bad8c4b27e0"),
    "pico-examples/uart_rx.pio": (_EXAMPLES, _EXAMPLES_REV, "pio/uart_rx/uart_rx.pio",
                                  "3619139ef1f64805dac9648de481f28e64a21b6a"),
    "pico-examples/spi.pio": (_EXAMPLES, _EXAMPLES_REV, "pio/spi/spi.pio",
                              "fe1098bf903bc162339d3a4c2a94ed0701f61c04"),
    "pico-examples/i2c.pio": (_EXAMPLES, _EXAMPLES_REV, "pio/i2c/i2c.pio",
                              "3808bccda39418d8ee04dd48a0826803a17b6841"),
    "pico-examples/ws2812.pio": (_EXAMPLES, "eca13acf57916a0bd5961028314006983894fc84",
                                 "pio/ws2812/ws2812.pio",
                                 "3c31fd6c9d6b05a210646e89b08cbee56a067337"),
    # not one of our programs, but the example of tools/examples/manchester.sh
    "pico-examples/manchester_encoding.pio": (_EXAMPLES, _EXAMPLES_REV,
                                              "pio/manchester_encoding/manchester_encoding.pio",
                                              "e1c00e4a71a2780eaeefae091d042324182592b4"),
    # the original of nec_rx
    "pico-examples/nec_receive.pio": (_EXAMPLES, _EXAMPLES_REV,
                                      "pio/ir_nec/nec_receive_library/nec_receive.pio",
                                      "27ca52f793146139256de625d179c3c73254a730"),
    "Pico-PIO-USB/usb_rx.pio": (_USB, _USB_REV, "src/usb_rx.pio",
                                "fc71dbf42b6708a44049001d6c51860983339ccf"),
    "Pico-PIO-USB/usb_tx.pio": (_USB, _USB_REV, "src/usb_tx.pio",
                                "607b9d822a19281fc23cf85cb5068ae053c5f8fb"),
}

#: Our own programs in the syntax of pioasm.
OWN = ["corollary/crc_stream.pio"]

_SPI = dict(out_pins=("mosi", 1), in_pins="miso", sideset_pins="sck", set_pins=("cs_n", 1),
            out_shift=(False, True, 8), in_shift=(False, True, 8),
            init=["set pins, 1", "set pindirs, 11"], init_set_pins=("cs_n", 4))
_I2C = dict(out_pins=("sda", 1), set_pins=("sda", 1), in_pins="sda", sideset_pins="scl",
            jmp_pin="sda", out_shift=(False, True, 16), in_shift=(False, True, 8),
            init=["set pins, 0", "set pindirs, 3"], init_set_pins=("sda", 2),
            oe_inv=["sda", "scl"], entry="entry_point")

#: The pins of SET for a program that has no `set pins`. Our configuration in Lean leaves the reset
#: value of PINCTRL there, and the default of the pico-sdk would be to have none.
_RESET_SET = (0, 5)

#: One row for each of our programs that has a source for pioasm.
#:   name     firmware/<name>.json, and the theorem `Corollary.Proofs.Pioasm.<name>`
#:   lean     the program in Lean that the theorem is about (None: there is no theorem)
#:   source   the file under tools/pio
#:   program  the `.program` in it
#:   config   the arguments of `pio2corollary.convert`. Pins have the names that are in "pins" of
#:            the firmware file, and "other_firmware.pin" is a pin of another one. `init` is in the
#:            syntax of pioasm, written as in tools/pio/isa.pio
#:   table    the firmware that this one belongs to and whose configuration, wrap and entry it has:
#:            `set_scl_sda` is a table of instructions that the I2C program executes
PORTS = [
    dict(name="uart_tx", lean="uartTxProgram", source="pico-examples/uart_tx.pio",
         program="uart_tx",
         config=dict(out_pins=("tx", 1), sideset_pins="tx", set_pins=("tx", 1),
                     init=["set pins, 1", "set pindirs, 1"])),
    dict(name="uart_rx", lean="uartRxProgram", source="pico-examples/uart_rx.pio",
         program="uart_rx",
         config=dict(in_pins="rx", jmp_pin="rx", set_pins=("rx", 1), init=["set pindirs, 0"])),
    dict(name="spi_cpha0", lean="spiProgram", source="pico-examples/spi.pio",
         program="spi_cpha0", config=_SPI),
    dict(name="spi_cpha1", lean="spiCpha1Program", source="pico-examples/spi.pio",
         program="spi_cpha1", config=_SPI),
    dict(name="i2c", lean="i2cProgram", source="pico-examples/i2c.pio", program="i2c",
         config=_I2C),
    dict(name="set_scl_sda", lean="{ i2cTable with sidesetPindirs := false }",
         source="pico-examples/i2c.pio", program="set_scl_sda", config={}, table="i2c"),
    dict(name="ws2812", lean="ws2812Program", source="pico-examples/ws2812.pio",
         program="ws2812",
         config=dict(sideset_pins="data", set_pins=("data", 1), out_shift=(False, True, 24),
                     init=["set pins, 0", "set pindirs, 1"])),
    dict(name="usb_tx", lean="usbTxProgram", source="Pico-PIO-USB/usb_tx.pio",
         program="usb_tx_dmdp",
         config=dict(clkdiv=4, sideset_pins="dp", set_pins=("dp", 2),
                     out_shift=(True, True, 32), init=["set pindirs, 0"], entry="reset")),
    dict(name="usb_edge", lean="usbEdgeProgram", source="Pico-PIO-USB/usb_rx.pio",
         program="usb_edge_detector",
         config=dict(clkdiv=2, jmp_pin="dp", in_pins="dm", in_shift=(False, False, 32),
                     in_inv=["dp", "dm"], entry="start", set_pins=_RESET_SET)),
    dict(name="usb_nrzi", lean="usbDecProgram", source="Pico-PIO-USB/usb_rx.pio",
         program="usb_nrzi_decoder",
         config=dict(jmp_pin="dm", in_shift=(True, True, 32), set_pins=_RESET_SET,
                     init=["mov osr, !null", "set x, 0"], in_inv=["usb_edge.dp", "dm"])),
    dict(name="crc_stream", lean=None, source="corollary/crc_stream.pio", program="crc_stream",
         config=dict(out_shift=(True, True, 8), crc_out=True, crc_right=True,
                     crc_poly=0xEDB88320, set_pins=_RESET_SET)),
    dict(name="nec_rx", lean="necRxProgram", source="pico-examples/nec_receive.pio",
         program="nec_receive",
         config=dict(clkdiv=1339, in_pins="ir", jmp_pin="ir", in_shift=(True, True, 32))),
]


# ---- the instruction set, as pioasm source ----

_CONDS = ["", "!x ", "x-- ", "!y ", "y-- ", "x!=y ", "pin ", "!osre "]
_MOV_DST = ["pins", "x", "y", "exec", "pc", "isr", "osr"]
_MOV_SRC = ["pins", "x", "y", "null", "status", "isr", "osr"]


def isa_programs():
    """The programs of isa.pio as [(name, directive lines, instruction lines)], in the order of
    `isaPrograms` in lean/Corollary/Proofs/Pioasm.lean. They have every operand of every instruction
    without side-set and delay, a jump for each condition and address, and `nop` with every delay
    and side-set value, for 0 to 5 side-set bits, and for 1 to 4 if the side-set is optional.
    `in status` is there too, because pioasm accepts it, although the RP2040 reserves it."""
    out = []

    def add(name, lines, directives=()):
        """Add a program, which has 1 to 32 instructions."""
        assert 1 <= len(lines) <= 32
        out.append((name, list(directives), lines))

    for pol in (0, 1):
        for src in ("gpio", "pin"):
            add("wait_%d_%s" % (pol, src), ["wait %d %s %d" % (pol, src, i) for i in range(32)])
    for pol in (0, 1):
        add("wait_%d_irq" % pol, ["wait %d irq %d%s" % (pol, i, rel)
                                  for rel in ("", " rel") for i in range(8)])
    for src in ("pins", "x", "y", "null", "status", "isr", "osr"):
        add("in_" + src, ["in %s, %d" % (src, n) for n in range(1, 33)])
    for dst in ("pins", "x", "y", "null", "pindirs", "pc", "isr", "exec"):
        add("out_" + dst, ["out %s, %d" % (dst, n) for n in range(1, 33)])
    add("push_pull", ["%s%s%s" % (name, cond, block)
                      for name, flag in (("push", " iffull"), ("pull", " ifempty"))
                      for cond in ("", flag) for block in (" block", " noblock")] + ["nop"])
    for dst in _MOV_DST:
        add("mov_" + dst, ["mov %s, %s%s" % (dst, op, src)
                           for op in ("", "!", "::") for src in _MOV_SRC])
    for name, mode in (("irq_set", ""), ("irq_wait", "wait "), ("irq_clear", "clear ")):
        add(name, ["irq %s%d%s" % (mode, i, rel) for rel in ("", " rel") for i in range(8)])
    for dst in ("pins", "x", "y", "pindirs"):
        add("set_" + dst, ["set %s, %d" % (dst, v) for v in range(32)])

    for c, cond in enumerate(_CONDS):
        add("jmp_%d" % c, ["l%d: jmp %sl%d" % (a, cond, a) for a in range(32)])

    def nop(side, delay):
        """A `nop` with this side-set value and this delay."""
        side = "" if side is None else " side %d" % side
        return "nop" + side + (" [%d]" % delay if delay else "")

    for k in range(6):
        add("side_%d" % k, [nop(s if k else None, d)
                            for s in range(2 ** k) for d in range(2 ** (5 - k))],
            [".side_set %d" % k] if k else [])
    for k in range(1, 5):
        add("side_%d_opt" % k,
            [nop(None, d) for d in range(2 ** (4 - k))]
            + [nop(s, d) for s in range(2 ** k) for d in range(2 ** (4 - k))],
            [".side_set %d opt" % k])
    return out


def isa_source():
    """The text of isa.pio."""
    text = ["; Generated by tools/ports.py: every PIO version 0 instruction, for the comparison",
            "; of Corollary's assembler with pioasm in lean/Corollary/Proofs/Pioasm.lean.", ".pio_version 0"]
    for name, directives, lines in isa_programs():
        text += ["", ".program " + name] + directives + ["    " + line for line in lines]
    return "\n".join(text) + "\n"


# ---- pioasm output, as stored ----

def asm_path(source):
    """The file with pioasm's output for this source."""
    return os.path.join(PIO, "pioasm", os.path.basename(source)[:-4] + ".json")


def assembled():
    """All `.pio` files under tools/pio, for which we keep pioasm's output."""
    return list(SOURCES) + OWN + ["isa.pio"]


def load_asm(source):
    """pioasm's output for this source, as we keep it."""
    with open(asm_path(source)) as f:
        return json.load(f)


def program(port):
    """The program of this row, as pioasm prints it."""
    return pio2corollary.select(load_asm(port["source"]), port["program"])


def words(prog):
    """The instruction words of a program that pioasm has printed."""
    return [int(i["hex"], 16) for i in prog["instructions"]]


def init_words(lines):
    """The words of instructions that are written as in isa.pio, looked up in pioasm's output for
    it."""
    table = {}
    for (_, _, source), prog in zip(isa_programs(), load_asm("isa.pio")["programs"]):
        table.update(zip(source, words(prog)))
    return [table[line] for line in lines]


def blob_id(path):
    """The hash that git has for the content of a file."""
    with open(path, "rb") as f:
        data = f.read()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def shipped(name):
    """The firmware file with this name."""
    with open(os.path.join(ROOT, "firmware", name + ".json")) as f:
        return json.load(f)


def image(port):
    """The program of this row, converted by pio2corollary, on the pins of the firmware file."""
    pins = shipped(port["name"])["pins"]

    def pin(p):
        """The number of a pin, which can be given by its name."""
        if isinstance(p, str) and "." in p:
            other, _, p = p.partition(".")
            return shipped(other)["pins"][p]
        return pins[p] if isinstance(p, str) else p

    cfg = dict(port["config"])
    for key in ("out_pins", "set_pins", "init_set_pins"):
        if key in cfg:
            cfg[key] = (pin(cfg[key][0]), cfg[key][1])
    for key in ("sideset_pins", "in_pins", "jmp_pin"):
        if key in cfg:
            cfg[key] = pin(cfg[key])
    for key in ("oe_inv", "out_inv", "in_inv"):
        if key in cfg:
            cfg[key] = [pin(p) for p in cfg[key]]
    cfg["init"] = init_words(cfg.get("init", ()))
    prog = program(port)
    with open(os.path.join(PIO, port["source"])) as f:
        labels = pio2corollary.checked_labels(f.read(), prog, [])
    return pio2corollary.convert(prog, labels, name=port["name"], pins=pins, **cfg)


# ---- the Lean tables ----

def _hex_rows(ws, indent, per_line=12):
    """Words in hex, with `per_line` of them on each line."""
    rows = [", ".join("0x%04x" % w for w in ws[i:i + per_line])
            for i in range(0, len(ws), per_line)]
    return (",\n" + " " * indent).join(rows)


def source_text(port):
    """Where a program comes from: repository, commit, file and name."""
    repo, rev, path, _ = SOURCES[port["source"]]
    return "%s@%s %s %s" % (repo.rsplit("/", 1)[1], rev[:8], path, port["program"])


def lean_ports():
    """The table of the ports for Lean, which the command `pioasm_ports` there reads."""
    rows = []
    for port in PORTS:
        if port["lean"] is None:
            continue
        prog = program(port)
        fields = ["words := [%s]" % _hex_rows(words(prog), 16, 10),
                  "wrapTarget := %d, wrap := %d" % (prog["wrapTarget"], prog["wrap"])]
        side = prog["sideset"]
        if side:
            fields[-1] += ", sideset := %d" % side["size"]
            fields[-1] += ", sideOpt := true" if side["optional"] else ""
            fields[-1] += ", sidePindirs := true" if side["pindirs"] else ""
        rows.append('  %s := %s\n    "%s"\n    { %s }' % (
            port["name"], port["lean"] if port["lean"].isidentifier() else "(%s)" % port["lean"],
            source_text(port), ",\n      ".join(fields)))
    return "pioasm_ports\n" + "\n".join(rows) + "\n"


def lean_isa():
    """The words that pioasm prints for isa.pio, as a definition in Lean."""
    programs = load_asm("isa.pio")["programs"]
    assert [p["name"] for p in programs] == [name for name, _, _ in isa_programs()]
    rows = ["  -- %s\n  [%s]" % (p["name"], _hex_rows(words(p), 3)) for p in programs]
    return "def isaWords : List (List (BitVec 16)) := [\n" + ",\n".join(rows) + "]\n"


GENERATED = {"ports": lean_ports, "isa": lean_isa}


def _marks(key):
    """The lines at the beginning and at the end of a generated section."""
    return ("-- BEGIN generated by `python3 tools/ports.py lean` (%s)\n" % key,
            "-- END generated (%s)\n" % key)


def lean_section(text, key):
    """The generated section `key` of the Lean file, without these two lines."""
    begin, end = _marks(key)
    return text[text.index(begin) + len(begin):text.index(end)]


def write_lean():
    """Write the generated sections of the Lean file again."""
    with open(LEAN) as f:
        text = f.read()
    for key, make in GENERATED.items():
        begin, end = _marks(key)
        text = text[:text.index(begin) + len(begin)] + make() + text[text.index(end):]
    with open(LEAN, "w") as f:
        f.write(text)


# ---- commands ----

def run_pioasm():
    """Write isa.pio, assemble all sources, and keep what pioasm prints."""
    pioasm = pio2corollary.find_pioasm()
    if not pioasm:
        sys.exit("no pioasm: run tools/build_pioasm.sh or set $PIOASM")
    with open(os.path.join(PIO, "isa.pio"), "w") as f:
        f.write(isa_source())
    os.makedirs(os.path.join(PIO, "pioasm"), exist_ok=True)
    for source in assembled():
        with open(asm_path(source), "w") as f:
            f.write(pio2corollary.run_pioasm(pioasm, os.path.join(PIO, source)))
        print("pioasm %s -> %s" % (source, os.path.relpath(asm_path(source), ROOT)))


def comparison():
    """One row for each port: firmware, source and program, pioasm's words, Corollary's words,
    verdict."""
    rows = []
    for port in PORTS:
        theirs, ours = words(program(port)), shipped(port["name"])["words"]
        rows.append((port["name"], "%s: %s" % (port["source"], port["program"]),
                     theirs, ours, "equal" if theirs == ours else "DIFFERENT"))
    return rows


def print_table():
    """Print the comparison as a Markdown table."""
    def fmt(ws):
        return " ".join("%04x" % w for w in ws)

    print("| firmware | pioasm source | words | pioasm | Corollary | |")
    print("|---|---|---|---|---|---|")
    for name, source, theirs, ours, verdict in comparison():
        print("| %s | %s | %d | `%s` | `%s` | %s |" % (
            name, source, len(theirs), fmt(theirs),
            "same" if theirs == ours else fmt(ours), verdict))


def main(argv):
    """Run the command on the command line."""
    command = argv[1] if len(argv) > 1 else ""
    if command == "pioasm":
        run_pioasm()
    elif command == "lean":
        write_lean()
    elif command == "table":
        print_table()
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)
