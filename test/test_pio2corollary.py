"""Compare the assembler and converter with Raspberry Pi’s pioasm.

    python -m unittest -v test_pio2corollary

This needs no simulator. The output of pioasm is stored in tools/pio/pioasm/, and for the programs
that we took from pico-examples and Pico-PIO-USB (tools/ports.py) the tests check that

* the words we ship are the words of pioasm, and tools/pio2corollary.py turns each original source
  into the firmware file that `corollary emit` writes, field by field
* the tables in lean/Corollary/Proofs/Pioasm.lean are the ones made from this output
* the sources in tools/pio/ are the original files (by their git blob ids)
* the converter takes the whole instruction set of PIO version 0 and refuses the rest
* the images of the worked example (tools/examples) are what its script writes.

If pioasm is installed (tools/build_pioasm.sh, or $PIOASM), the stored output is also compared with
what it prints now. Otherwise these tests are skipped.
"""

import contextlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "host"))

import pio2corollary  # noqa: E402
import ports  # noqa: E402
from corollary_host import Corollary  # noqa: E402

PIOASM = pio2corollary.find_pioasm()

#: Programs whose labels have other names in Lean than in the original. We compare their listings
#: with addresses in the place of the names.
LABELS_DIFFER = {
    "i2c": "Lean marks the wrap with a `wrap_end` label, upstream with `.wrap`",
    "ws2812": "upstream has a `do_one` label that nothing jumps to",
    "usb_tx": "the Lean source has its own label names",
    "usb_edge": "Lean marks the wrap with a `wrap_end` label",
    "usb_nrzi": "upstream puts several labels on one address, some in capitals",
}

_ROW = re.compile(r"(\d\d) ([0-9a-f]{4})  (?:(\w+):)?\s*(.*)$")
_JMP = re.compile(r"(jmp(?: (?:!x|x--|!y|y--|x!=y|pin|!osre))?) (\w+)(.*)$")


def by_address(listing):
    """The rows (address, word, instruction) of a listing, with the targets of jumps as addresses."""
    rows = [_ROW.match(line).groups() for line in listing.split("\n")]
    labels = {label: int(addr) for addr, _, label, _ in rows if label}
    out = []
    for addr, word, _, text in rows:
        jmp = _JMP.match(text)
        if jmp:
            text = "%s %s%s" % (jmp.group(1), labels.get(jmp.group(2), jmp.group(2)), jmp.group(3))
        out.append((addr, word, text))
    return out


def program(words, **fields):
    """A program as pioasm's JSON output describes it."""
    prog = {"name": "t", "pioVersion": 0, "wrapTarget": 0, "wrap": len(words) - 1, "origin": -1,
            "publicLabels": {}, "in": None, "out": None, "setCount": None, "sideset": None,
            "movStatus": None, "fifoConfig": None, "clockDiv": None,
            "instructions": [{"hex": "%04X" % w} for w in words]}
    prog.update(fields)
    return prog


def cli_args(port, pins, with_pioasm):
    """The command line of tools/pio2corollary.py for one of our programs. Without pioasm it gets
    the stored output, and the init instructions as words."""
    cfg = port["config"]
    args = [os.path.join(ports.PIO, port["source"]), "-p", port["program"], "--name", port["name"]]
    if not with_pioasm:
        args += ["--asm-json", ports.asm_path(port["source"])]
    for name, gpio in sorted(pins.items()):
        args += ["--pin", "%s=%d" % (name, gpio)]

    def pin(p):
        if isinstance(p, str) and "." in p:
            other, _, p = p.partition(".")
            return str(ports.shipped(other)["pins"][p])
        return str(p)

    for key in ("out_pins", "set_pins", "init_set_pins"):
        if key in cfg:
            args += ["--" + key.replace("_", "-"), pin(cfg[key][0]), str(cfg[key][1])]
    for key in ("sideset_pins", "in_pins", "jmp_pin", "entry", "clkdiv", "crc_poly"):
        if key in cfg:
            args += ["--" + key.replace("_", "-"), pin(cfg[key])]
    for key in ("out_shift", "in_shift"):
        if key in cfg:
            right, auto, threshold = cfg[key]
            args += ["--" + key.replace("_", "-"), "right" if right else "left",
                     "auto" if auto else "manual", str(threshold)]
    for key in ("oe_inv", "out_inv", "in_inv"):
        if key in cfg:
            args += ["--" + key.replace("_", "-"), ",".join(pin(p) for p in cfg[key])]
    for key in ("crc_in", "crc_out", "crc_right"):
        if cfg.get(key):
            args.append("--" + key.replace("_", "-"))
    init = cfg.get("init", [])
    for line in init if with_pioasm else ["0x%04x" % w for w in ports.init_words(init)]:
        args += ["--init", line]
    return args


def run_cli(args):
    """(exit code, standard output, standard error) of tools/pio2corollary.py."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = pio2corollary.main(args)
    return code, out.getvalue(), err.getvalue()


class Recorder(Corollary):
    """The driver, but it writes down what it would send."""

    def __init__(self):
        self.writes = []
        super().__init__(None, timeout_ms=1)

    def _apply(self):
        pass

    def write(self, addr, value):
        self.writes.append((addr, value))

    def read(self, addr):
        return dict(self.writes).get(addr, 0)


class Sources(unittest.TestCase):
    """The files in tools/pio."""
    def test_upstream_files_unchanged(self):
        """The sources are byte for byte the ones of the commits named in tools/ports.py."""
        for source, (_, _, _, blob) in ports.SOURCES.items():
            with self.subTest(source=source):
                self.assertEqual(ports.blob_id(os.path.join(ports.PIO, source)), blob)

    def test_generated_source_in_step(self):
        """tools/pio/isa.pio, which has the whole instruction set, is what tools/ports.py writes."""
        with open(os.path.join(ports.PIO, "isa.pio")) as f:
            self.assertEqual(f.read(), ports.isa_source(), "run: python3 tools/ports.py pioasm")

    def test_stored_output_is_of_the_pinned_pioasm(self):
        """The stored output comes from the version of pioasm that tools/build_pioasm.sh builds."""
        for source in ports.assembled():
            with self.subTest(source=source):
                self.assertEqual(ports.load_asm(source)["pioASMVersion"], ports.PIOASM_VERSION)
        with open(os.path.join(ROOT, "tools", "build_pioasm.sh")) as f:
            self.assertIn(ports.PICO_SDK[1], f.read())

    @unittest.skipUnless(PIOASM, "pioasm is not installed (tools/build_pioasm.sh)")
    def test_pioasm_prints_the_stored_output(self):
        """pioasm prints the same today."""
        for source in ports.assembled():
            with self.subTest(source=source):
                now = json.loads(pio2corollary.run_pioasm(PIOASM, os.path.join(ports.PIO, source)))
                stored = ports.load_asm(source)
                now.pop("pioASMVersion"), stored.pop("pioASMVersion")
                self.assertEqual(now, stored)

    def test_label_scan_agrees_with_pioasm(self):
        """We read the labels from the source ourselves, since pioasm's output doesn't have the
        private ones. The public ones have to agree."""
        for source in list(ports.SOURCES) + ports.OWN:
            with open(os.path.join(ports.PIO, source)) as f:
                text = f.read()
            for prog in ports.load_asm(source)["programs"]:
                with self.subTest(source=source, program=prog["name"]):
                    notes = []
                    pio2corollary.checked_labels(text, prog, notes)
                    self.assertEqual(notes, [])


class LeanTables(unittest.TestCase):
    """What lean/Corollary/Proofs/Pioasm.lean says about pioasm's output."""
    def test_tables_are_the_generated_ones(self):
        """The tables in the Lean file are what tools/ports.py makes from the stored output."""
        with open(ports.LEAN) as f:
            text = f.read()
        for key, make in ports.GENERATED.items():
            with self.subTest(table=key):
                self.assertEqual(ports.lean_section(text, key), make(),
                                 "run: python3 tools/ports.py lean")

    def test_instruction_set_counts(self):
        """The numbers of instructions in the text of the Lean file are right."""
        sizes = [len(lines) for _, _, lines in ports.isa_programs()]
        self.assertEqual((len(sizes), sum(sizes[:36]), sum(sizes[36:44]), sum(sizes[44:])),
                         (54, 972, 256, 271))
        with open(ports.LEAN) as f:
            text = f.read()
        for stated in ("972 instructions in 36 programs", "256 in 8 programs",
                       "271 in 10 programs", "all 1,499"):
            self.assertIn(stated, text)
        stored = ports.load_asm("isa.pio")["programs"]
        self.assertEqual([len(p["instructions"]) for p in stored], sizes)


class Ports(unittest.TestCase):
    """The programs that we took from other projects."""
    def test_shipped_words_are_pioasms(self):
        """The words of our firmware are the words of pioasm."""
        for name, source, theirs, ours, _ in ports.comparison():
            with self.subTest(firmware=name, source=source):
                self.assertEqual(ours, theirs)

    def test_converted_image_is_the_shipped_one(self):
        """The converter makes our firmware file from the original source, field by field."""
        for port in ports.PORTS:
            image, shipped = ports.image(port), ports.shipped(port["name"])
            # A table of instructions has the configuration of the program that runs it.
            carried = ("config", "wrap", "entry") if "table" in port else ()
            for key in sorted(set(image) | set(shipped)):
                with self.subTest(firmware=port["name"], field=key):
                    if key in ("origin", "relocatable") and key not in shipped:
                        continue  # a firmware file without these fields is still fine
                    if key in carried:
                        self.assertEqual(shipped[key], ports.shipped(port["table"])[key])
                    elif key == "listing" and port["name"] in LABELS_DIFFER:
                        self.assertEqual(by_address(image[key]), by_address(shipped[key]))
                    else:
                        self.assertEqual(image[key], shipped[key])

    def test_command_line(self):
        """The command line gives the same image as the function: through pioasm if it's installed,
        and from its stored output otherwise."""
        for port in ports.PORTS:
            with self.subTest(firmware=port["name"]):
                pins = ports.shipped(port["name"])["pins"]
                code, out, err = run_cli(cli_args(port, pins, bool(PIOASM)))
                self.assertEqual((code, json.loads(out or "null")), (0, ports.image(port)), err)
                self.assertEqual(out, pio2corollary.dumps(ports.image(port)))

    def test_only_usb_tx_is_tied_to_its_address(self):
        """usb_tx takes jump targets from data, so it can't be moved. All others can."""
        fixed = [p["name"] for p in ports.PORTS if not ports.image(p)["relocatable"]]
        self.assertEqual(fixed, ["usb_tx"])

    def test_driver_loads_the_converted_image(self):
        """`Corollary.load` takes the converted image and writes the same registers as for the one
        we ship."""
        for port in ports.PORTS:
            with self.subTest(firmware=port["name"]):
                shipped = ports.shipped(port["name"])
                ours, theirs = Recorder(), Recorder()
                ours.load(0, ports.image(port))
                theirs.load(0, shipped)
                if "table" not in port:
                    self.assertEqual(ours.writes, theirs.writes)
                memory = dict(ours.writes)
                self.assertEqual([memory[Corollary.IMEM + a] for a in range(len(shipped["words"]))],
                                 shipped["words"])


class InstructionSet(unittest.TestCase):
    """Which instructions the converter takes, and how it writes them in a listing."""
    def setUp(self):
        self.programs = ports.load_asm("isa.pio")["programs"]
        self.words = [w for p in self.programs for w in ports.words(p)]

    def test_accepts_exactly_version_0_and_the_crc_moves(self):
        """Over all 65,536 words. The converter takes what pioasm writes for version 0, with any
        delay and side-set, except `in status`, which the RP2040 reserves. It also takes `irq` with
        both `clear` and `wait`, which pioasm has no way to write (PIO and Corollary ignore the
        `wait` there), and Corollary's two instructions for the CRC (`mov` to code 3 and from code
        4)."""
        status = {w for p in self.programs if p["name"] == "in_status" for w in ports.words(p)}
        self.assertEqual(status, set(range(0x40A0, 0x40C0)))
        base = {w & 0xE0FF for w in self.words} - status
        for word in range(1 << 16):
            clear_wait = word >> 13 == 6 and word & 0xE8 == 0x60
            crc = (word >> 13 == 5 and ((word >> 5) & 7 == 3 or word & 7 == 4)
                   and (word >> 3) & 3 != 3)
            expected = word & 0xE0FF in base or clear_wait or crc
            if (pio2corollary.unsupported(word) is None) != expected:
                self.fail("word %04x: %s" % (word, pio2corollary.unsupported(word)))
            pio2corollary.statement(word)  # every word can be written in a listing

    def test_rejects_rp2350_and_reserved_encodings(self):
        """It refuses what only the RP2350 has (version 1), and words that mean nothing in version
        0."""
        for word, version in ((0xA061, 1), (0x20E0, 1), (0xC00A, 1), (0x8010, 1), (0x809A, 1),
                              (0xC019, 1), (0x20CA, 1), (0x12088, 1), (0x4081, 0), (0x40A1, 0),
                              (0xA038, 0), (0xC080, 0), (0xE060, 0)):
            with self.subTest(word="%04x" % word):
                self.assertIsNotNone(pio2corollary.unsupported(word, version))
                with self.assertRaises(pio2corollary.Unsupported):
                    pio2corollary.convert(program([word], pioVersion=version))

    def test_listing_reads_as_the_source(self):
        """A listing has each instruction of isa.pio as the source has it, except for five things
        that we write in our own way: `block` is the default and left out, `mov y, y` is `nop`
        (they're the same word), a relative `wait irq` has the number in its field, the reserved
        source of `in status` is `?5`, and labels are in a column of their own."""
        for (name, directives, lines), prog in zip(ports.isa_programs(), self.programs):
            side = prog["sideset"] or {"size": 0, "optional": False}
            labels = {a: "l%d" % a for a in range(32)} if name.startswith("jmp") else {}
            listing = pio2corollary.listing(ports.words(prog), labels,
                                       side["size"] - side["optional"], side["optional"])
            for line, row in zip(lines, listing.split("\n")):
                line = re.sub(r"^l\d+: ", "", line.replace(" block", ""))
                line = "nop" if line == "mov y, y" else line.replace("in status,", "in ?5,")
                rel = re.match(r"wait (\d) irq (\d) rel$", line)
                if rel:
                    line = "wait %s irq %d" % (rel.group(1), int(rel.group(2)) + 16)
                with self.subTest(program=name, line=line):
                    self.assertEqual(_ROW.match(row).group(4), line)


class Limits(unittest.TestCase):
    """What the converter refuses, what it warns about, and how it reads the options and directives."""
    def rejected(self, prog, **options):
        """The message with which the converter refuses this program."""
        with self.assertRaises(pio2corollary.Unsupported) as caught:
            pio2corollary.convert(prog, **options)
        return str(caught.exception)

    def test_directives_without_a_corollary_counterpart(self):
        """Directives that ask for something that Corollary doesn't have."""
        nop = [0xA042]
        self.assertIn(".origin", self.rejected(program(nop, origin=4)))
        self.assertIn("fraction", self.rejected(program(nop, clockDiv={"int": 2, "frac": 128})))
        self.assertIn("PUTGET", self.rejected(program(nop, fifoConfig="PIO_FIFO_JOIN_PUTGET")))
        self.assertIn("irq", self.rejected(
            program(nop, movStatus={"type": "STATUS_IRQ_SET", "n": 1})))
        self.assertIn("status level", self.rejected(
            program(nop, movStatus={"type": "STATUS_TX_LESSTHAN", "n": 8})))
        self.assertIn(".in 3", self.rejected(
            program(nop, **{"in": {"pinCount": 3, "right": True, "autopush": False,
                                   "threshold": 32}})))
        self.assertIn("33 instructions", self.rejected(program(nop * 33)))

    def test_output_of_an_older_pioasm(self):
        """The JSON output of pioasm has the PIO version and the directives only from pico-sdk 2.3.0
        on, so the converter asks for a newer one."""
        old = {k: v for k, v in program([0xA042]).items()
               if k in ("name", "wrapTarget", "wrap", "origin", "sideset", "instructions")}
        self.assertIn("2.3.0", self.rejected(old))

    def test_options_out_of_range(self):
        """Options with values that don't fit into their registers or name no pin."""
        nop = program([0xA042])
        self.assertIn("above 32", self.rejected(nop, out_pins=(0, 33)))
        self.assertIn("above 5", self.rejected(nop, set_pins=(0, 6)))
        self.assertIn("threshold", self.rejected(nop, out_shift=(True, True, 33)))
        self.assertIn("1..65535", self.rejected(nop, clkdiv=0))
        self.assertIn("delay or side-set", self.rejected(nop, init=[0xE101]))
        self.assertIn("16 bit", self.rejected(nop, init=[0x1E001]))
        self.assertIn("GPIO 8", self.rejected(nop, oe_inv=[8]))
        self.assertIn("GPIO 15", self.rejected(nop, out_inv=[15]))
        self.assertIn("GPIO 9", self.rejected(nop, in_inv=[9]))
        self.assertEqual(pio2corollary.convert(nop, oe_inv=[7], out_inv=[14], in_inv=[7, 15, 19])
                         ["in_inv"], 1 << 7 | 1 << 15 | 1 << 19)
        self.assertIn("unknown pin", self.rejected(nop, in_pins="nowhere"))
        self.assertIn("pin = 32", self.rejected(nop, in_pins=32))
        self.assertIn("entry", self.rejected(nop, entry="nowhere"))
        self.assertIn("entry", self.rejected(nop, entry=1))

    def test_pins_that_do_not_exist(self):
        """A note names every GPIO above 19 that the program or its settings use."""
        def absent(words, **options):
            notes = []
            pio2corollary.convert(program(words), notes=notes, **options)
            return notes

        self.assertEqual(absent([0xA042]), [])
        self.assertEqual(absent([0xA042], set_pins=(15, 5), out_pins=(0, 20)), [])
        for words, options, pins in (
                ([0x2099], {}, "25"),                              # wait 1 gpio 25
                ([0x20A3], {"in_pins": 18}, "21"),                 # wait 1 pin 3
                ([0x4001], {"in_pins": 20}, "20"),                 # in pins, 1
                ([0xA042], {"out_pins": (18, 4)}, "20, 21"),
                ([0xA042], {"set_pins": (30, 3)}, "30, 31"),       # wraps to GPIO 0
                ([0xA042], {"init_set_pins": (19, 2)}, "20"),
                ([0xA042], {"jmp_pin": 31}, "31")):
            with self.subTest(words=words, options=options):
                notes = absent(words, **options)
                self.assertEqual(len(notes), 1)
                self.assertIn("GPIO %s:" % pins, notes[0])

    def test_defaults_are_the_pico_sdk_default_configuration(self):
        """Without any options, the settings are the defaults of the pico-sdk: no OUT, SET or
        side-set pins, both shifts to the right, no autopush or autopull, thresholds of 32, divider
        1, and a start at the first instruction."""
        image = pio2corollary.convert(program([0xA042, 0xA042]))
        self.assertEqual(image["config"], {"clkdiv": 1, "execctrl": 1 << 5, "shiftctrl": 0b1100,
                                           "pinctrl": 0, "crcpoly": 0})
        self.assertEqual((image["entry"], image["init"], image["init_pinctrl"]), (0, [], None))

    #: Text that pioasm skips: a comment after `;` with a `/*` in it, a C comment with a `;` and a
    #: label in it, and a block of code, which only ends at a line that begins with `%}`.
    TRICKY = """.program alpha
first:
    nop ; old /* x
again: ; */
    jmp again
/* hidden: ; nop
   nop */
% c-sdk {
    switch (x) {
    default: nop
       %}
    }
%}
PUBLIC  last: nop // end
.program beta
only:
    .word 0
"""

    def test_label_scan(self):
        """The labels are found in spite of all that."""
        self.assertEqual(pio2corollary.scan_labels(self.TRICKY), {
            "alpha": ([("first", 0), ("again", 1), ("last", 2)], 3), "beta": ([("only", 0)], 1)})

    @unittest.skipUnless(PIOASM, "pioasm is not installed (tools/build_pioasm.sh)")
    def test_label_scan_reads_the_source_as_pioasm_does(self):
        """pioasm sees the same programs and labels in this text."""
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "t.pio")
            with open(path, "w") as f:
                f.write(self.TRICKY)
            programs = json.loads(pio2corollary.run_pioasm(PIOASM, path))["programs"]
        scan = pio2corollary.scan_labels(self.TRICKY)
        self.assertEqual({p["name"]: len(p["instructions"]) for p in programs},
                         {name: count for name, (_, count) in scan.items()})
        self.assertEqual(programs[0]["publicLabels"], {"last": 2})
        self.assertEqual(programs[0]["instructions"][1]["hex"], "0001")    # jmp again

    def test_directives_become_configuration(self):
        """Each directive ends up in its field of the registers, and an option on the command line
        wins over it."""
        prog = program([0xA042, 0xA042], origin=0, setCount=3, fifoConfig="PIO_FIFO_JOIN_TX",
                       clockDiv={"int": 7, "frac": 0},
                       movStatus={"type": "STATUS_RX_LESSTHAN", "n": 2},
                       sideset={"size": 3, "optional": True, "pindirs": True},
                       out={"pinCount": 2, "right": False, "autopull": True, "threshold": 8},
                       **{"in": {"pinCount": 32, "right": False, "autopush": True,
                                 "threshold": 16}})
        notes = []
        image = pio2corollary.convert(prog, notes=notes)
        cfg = image["config"]
        self.assertEqual(cfg["clkdiv"], 7)
        self.assertEqual(cfg["execctrl"], 1 << 5 | 1 << 15 | 1 << 16 | 1 << 17 | 2 << 18)
        self.assertEqual(cfg["shiftctrl"], 0b11 | 16 << 4 | 8 << 9)
        self.assertEqual(cfg["pinctrl"], 2 << 20 | 3 << 26 | 2 << 29)
        self.assertEqual((image["origin"], image["relocatable"]), (0, False))
        self.assertEqual(len(notes), 1)
        self.assertIn("FIFO", notes[0])
        # an option wins over a directive
        cfg = pio2corollary.convert(prog, clkdiv=3, out_shift=(True, False, 32),
                               mov_status=("tx", 1), set_pins=(4, 1))["config"]
        self.assertEqual(cfg["clkdiv"], 3)
        self.assertEqual(cfg["shiftctrl"], 0b1001 | 16 << 4)
        self.assertEqual(cfg["execctrl"], 1 << 5 | 1 << 15 | 1 << 16 | 1 << 18)
        self.assertEqual(cfg["pinctrl"], 4 << 5 | 2 << 20 | 1 << 26 | 2 << 29)

    def test_crc_moves_written_as_words(self):
        """A program for version 0 can use Corollary's CRC register by writing the instruction as a
        `.word`, and gets a note about it."""
        notes = []
        image = pio2corollary.convert(program([0xA06B, 0xA0C4]), notes=notes)
        self.assertEqual([row[2] for row in by_address(image["listing"])],
                         ["mov crc, !null", "mov isr, crc"])
        self.assertEqual(len(notes), 2)

    def test_check_reports_each_program(self):
        """`--check` says `ok` for every program in the stored sources."""
        for source in list(ports.SOURCES) + ports.OWN:
            names = [p["name"] for p in ports.load_asm(source)["programs"]]
            code, out, err = run_cli([os.path.join(ports.PIO, source), "--check",
                                      "--asm-json", ports.asm_path(source)])
            with self.subTest(source=source):
                self.assertEqual(code, 0, err)
                self.assertEqual([line.split(" (")[0] for line in out.splitlines()], names)
                self.assertTrue(all(line.endswith("words): ok") for line in out.splitlines()))

    def test_choosing_a_program(self):
        """If a file has several programs, the name of one has to be given."""
        asm = ports.load_asm("pico-examples/spi.pio")
        self.assertEqual(pio2corollary.select(asm, "spi_cpha1")["name"], "spi_cpha1")
        self.assertEqual(pio2corollary.select({"programs": asm["programs"][:1]})["name"], "spi_cpha0")
        for name in (None, "spi_cpha2"):
            with self.assertRaises(pio2corollary.Unsupported) as caught:
                pio2corollary.select(asm, name)
            self.assertIn("spi_cpha0, spi_cpha1, spi_cpha0_cs, spi_cpha1_cs", str(caught.exception))

    @unittest.skipUnless(PIOASM, "pioasm is not installed (tools/build_pioasm.sh)")
    def test_directives_through_pioasm(self):
        """The program of `test_directives_become_configuration` as source text. pioasm reports its
        directives the way that test has them."""
        source = """.pio_version 0
.program t
.origin 0
.side_set 2 opt pindirs
.in 32 left auto 16
.out 2 left auto 8
.set 3
.mov_status rxfifo < 2
.clock_div 7
.fifo tx
    nop
    nop
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "t.pio")
            with open(path, "w") as f:
                f.write(source)
            code, out, err = run_cli([path])
            check, listed, _ = run_cli([path, "--check"])
        self.assertEqual(code, 0, err)
        image = json.loads(out)
        self.assertEqual(image["config"], {
            "clkdiv": 7, "crcpoly": 0, "execctrl": 1 << 5 | 1 << 15 | 1 << 16 | 1 << 17 | 2 << 18,
            "shiftctrl": 0b11 | 16 << 4 | 8 << 9, "pinctrl": 2 << 20 | 3 << 26 | 2 << 29})
        self.assertEqual((image["origin"], image["relocatable"]), (0, False))
        self.assertIn("PIO_FIFO_JOIN_TX ignored", err)
        self.assertEqual(check, 0)
        self.assertIn("t (2 words): ok; note: PIO_FIFO_JOIN_TX ignored", listed)

    @unittest.skipUnless(PIOASM, "pioasm is not installed (tools/build_pioasm.sh)")
    def test_rp2350_source_through_pioasm(self):
        """A source for version 1. Every instruction is refused, `wait gpio 40` because its word has
        17 bits, and `--check` ends with exit code 2."""
        lines = ["mov pindirs, x", "wait 1 jmppin", "irq prev 2", "irq next 1",
                 "wait 1 irq prev 2", "wait 1 gpio 40"]
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "t.pio")
            with open(path, "w") as f:
                f.write(".pio_version 1\n.program t\n" + "".join("    %s\n" % l for l in lines))
            code, out, err = run_cli([path])
            check, listed, _ = run_cli([path, "--check"])
        self.assertEqual((code, out, check), (2, "", 2))
        self.assertEqual(len(err.splitlines()), len(lines))
        for addr in range(len(lines)):
            self.assertIn("address %d," % addr, err)
        self.assertIn("16 bit", err)
        self.assertTrue(listed.startswith("t (6 words): address 0"))

    def test_command_line_reports_what_corollary_lacks(self):
        """The error message names the instructions that Corollary doesn't have."""
        with tempfile.TemporaryDirectory() as tmp:
            source, asm = os.path.join(tmp, "t.pio"), os.path.join(tmp, "t.json")
            with open(source, "w") as f:
                f.write(".pio_version 1\n.program t\n    mov pindirs, x\n    wait 1 jmppin\n")
            with open(asm, "w") as f:
                json.dump({"programs": [program([0xA061, 0x20E0], pioVersion=1)]}, f)
            code, out, err = run_cli([source, "--asm-json", asm])
        self.assertEqual((code, out), (2, ""))
        self.assertIn("mov pindirs (RP2350)", err)
        self.assertIn("wait jmppin (RP2350)", err)


class Example(unittest.TestCase):
    """tools/examples: the Manchester programs of pico-examples, which we don't ship as firmware.
    tools/examples/test_manchester.py runs them on the Verilog."""

    NAMES = ("manchester_tx", "manchester_rx")
    DIR = os.path.join(ROOT, "tools", "examples")

    def stored(self, name):
        """The image in tools/examples, as text."""
        with open(os.path.join(self.DIR, name + ".json")) as f:
            return f.read()

    def test_images_hold_pioasms_words(self):
        """The words of the images are the words of pioasm."""
        asm = ports.load_asm("pico-examples/manchester_encoding.pio")
        for name in self.NAMES:
            with self.subTest(program=name):
                image = json.loads(self.stored(name))
                self.assertEqual(image["words"], ports.words(pio2corollary.select(asm, name)))
                self.assertFalse(os.path.exists(os.path.join(ROOT, "firmware", name + ".json")))

    @unittest.skipUnless(PIOASM, "pioasm is not installed (tools/build_pioasm.sh)")
    def test_script_writes_the_stored_images(self):
        """tools/examples/manchester.sh writes exactly these files."""
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(["sh", os.path.join(self.DIR, "manchester.sh"), tmp], check=True,
                           env=dict(os.environ, PIOASM=PIOASM))
            for name in self.NAMES:
                with self.subTest(program=name), open(os.path.join(tmp, name + ".json")) as f:
                    self.assertEqual(f.read(), self.stored(name))


if __name__ == "__main__":
    unittest.main()
