#!/usr/bin/env python3
"""Extract drawings from the expected text output of Hardcaml tests.

    drawings.py show <tests.ml>                      every signal of one bit in every picture of the file, as a line of cells
    drawings.py write <test_uart.ml> <directory>     the drawings of this folder, from Jane Street's hardcaml_hobby_boards_kernel

Each clock of the test becomes a cell. If a signal changes in the middle of a clock, or if there are
several clocks or none, the cells are the longest ones that fit every edge. `?` stands for an X in
the picture and `.` for a Z.

If the picture also has the line of a state machine, there is a second version with a letter in
every clock that the machine calls `Data` or `Pari...`. These letters are the payload. A signal that
comes out of a register shows a state one clock after the machine has it, so for `txd` the letters
are one clock later.
"""
import argparse
import itertools
import math
import pathlib
import re
import sys

LETTERS = "abcdefghijklmnopqrstuvwxyz"
REGISTERED = {"txd"}

# The number of the picture, the signal, the line of the drawing, its name, and cells to put in front
# and behind. We leave out the first clock of each test, which is its reset. The receiver's test
# begins with the start bit, so it gets an idle bit in front. The last picture is cut off at its
# right edge, so it gets one behind.
TESTS = [(1, "txd", "out 1", "tx_5n1", "", ""), (2, "txd", "out 1", "tx_9n1", "", ""), (3, "txd", "out 1", "tx_6n2", "", ""), (4, "txd", "out 1", "tx_7e1", "", ""),
         (5, "txd", "out 1", "tx_7o1", "", ""), (6, "rxd", "in  2", "rx_5n1", "-", ""), (7, "txd", "out 1", "tx_two_6n1", "", "-")]
WORD = "110110110"                                                       # what the first five tests send. The first digit is the highest bit, as in Hardcaml's `of_string`


HEADER = re.compile(r"(┌S[^┌┐]*┐)(┌V[^┌┐]*┐)?(┌W[^┌┐]*┐)$")            # the line above the names, the values (if they are printed) and the waves


def frames(text):
    """For each picture its rows, as pairs: the text in the column of the names, and the text in the
    column of the waves."""
    lines = [line.strip() for line in text.splitlines()]
    for i, line in enumerate(lines):
        header = HEADER.search(line)
        if header:
            names, waves = len(header[1]), len(header[3])
            yield [(row[1:names - 1].strip(), row[1 - waves:-1]) for row in itertools.takewhile(lambda row: row.startswith("│"), lines[i + 1:])]


def levels(top, bottom):
    """A signal of one bit at each character, up to the end of its line: `-` high, `_` low, `?` X,
    `.` Z, and `*` if several edges share the character. None if this isn't such a signal."""
    found = ""
    for high, low, next_high, next_low in zip(top, bottom, top[1:] + " ", bottom[1:] + " "):
        if high + low == "  ":
            break
        if high == "╥":
            found += "*"
        elif high == "X" or high == "┌" and next_high == "X":            # Hardcaml writes the letter behind the edge
            found += "?"
        elif low == "Z" or low == "└" and next_low == "Z":
            found += "."
        elif high in "─┌" and low in " ┘":
            found += "-"
        elif low in "─└" and high in " ┐":
            found += "_"
        else:
            return None
    return found or None


def one_bit(rows):
    """The signals of one bit. They have two rows, with the name in the first. All others have
    three, with the name in the middle."""
    i = 0
    while i + 1 < len(rows):
        (name, top), (below, bottom) = rows[i:i + 2]
        line = levels(top, bottom) if name and not below else None
        if line:
            yield name, line
        i += 2 if name else 3 if below and "─" in top else 1


def period(name, line):
    """How far apart the rising edges of a clock are, or None for any other signal."""
    edges = [m.start() for m in re.finditer("-(?=_)|_(?=-)", line)]
    steps = {b - a for a, b in zip(edges, edges[2:])}
    return steps.pop() if re.search("clock|clk", name) and len(steps) == 1 else None


def grid(rows):
    """Four things about a picture: the signals of one bit as (name, level at each character),
    without the clocks and without those that are printed too small; how many characters a cell has;
    the clocks with their periods; and the names of the signals that are too small."""
    lines = list(one_bit(rows))
    clocks = {name: period(name, line) for name, line in lines if period(name, line)}
    small = [name for name, line in lines if "*" in line]
    lines = [(name, line) for name, line in lines if name not in clocks and name not in small]
    edges = [i for _, line in lines for i in range(1, len(line)) if line[i] != line[i - 1]]
    return lines, math.gcd(*clocks.values(), *edges) or max((len(line) for _, line in lines), default=1), clocks, small


def pictures(text):
    """For each picture {signal: (cells, cells with letters or None)}, and a list of remarks."""
    for rows in frames(text):
        (lines, width, clocks, small), remarks = grid(rows), []
        if any(cell != width for cell in clocks.values()):
            remarks.append(" and ".join(f"{cell // width} cells for each clock of {name}" for name, cell in clocks.items()))
        if small:
            remarks.append(f"too small for {' '.join(small)}: several edges in one character, so print it with a larger wave_scale")

        def states():
            """The state of the machine in each clock, as the picture prints it."""
            row = next((wave for name, wave in rows if re.match(r"(\w+\$)?sm_", name)), None)
            if row is not None and width in clocks.values():
                for middle in range(width // 2, len(row), width):
                    yield row[row[:middle + 1].rfind("│") + 1:].split("│")[0].strip()
        machine, found = list(states()), {}
        for name, line in lines:
            cells = "".join(line[at] for at in range(0, len(line), width) if at + width // 2 < len(line))          # the last cell counts if we can still see its middle
            shift, letters, n = int(name in REGISTERED), "", 0
            for level, state in zip(cells, machine[:1] * shift + machine):
                payload = state.startswith(("Data", "Pari"))
                letters += LETTERS[n % len(LETTERS)] if payload else level
                n += payload
            while name in found:                                         # two long names can look the same in a narrow picture
                name += "'"
            found[name] = cells, letters if 0 < n <= len(LETTERS) else None
        yield found, remarks


def main():
    """Print the signals of a file, or write the drawings of this folder."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("what", choices=["show", "write"])
    ap.add_argument("tests", type=pathlib.Path)
    ap.add_argument("directory", type=pathlib.Path, nargs="?")
    a = ap.parse_args()
    found = list(pictures(a.tests.read_text(encoding="utf-8")))
    if a.what == "show":
        for i, (signals, remarks) in enumerate(found, 1):
            print(", ".join([f"picture {i}"] + remarks))
            for name, (cells, letters) in signals.items():
                print(f"  {name:12} {cells}" + (f"  or  {letters}" if letters else ""))
        return
    wire = a.directory / "wire"
    wire.mkdir(parents=True, exist_ok=True)
    for number, signal, line, name, front, behind in TESTS:
        printed, letters = found[number - 1][0][signal]
        if number <= 5:                                                  # the letters are where the test has the bits of its word, the lowest first, and then the parity bit
            bits = [int(p == "-") for p, c in zip(printed, letters) if c.isalpha()]
            size = int(name[3])
            data = [int(x) for x in reversed(WORD)][:size]
            assert bits == data + ([] if name[4] == "n" else [sum(data) % 2 ^ (name[4] == "o")]), name
        head = f"# {name}: picture {number} of test/test_uart.ml in janestreet/hardcaml_hobby_boards_kernel (MIT License, see THIRD_PARTY_NOTICES.md), without its reset clock\n"
        (a.directory / f"{name}_letters.txt").write_text(f"{head}# 217 clocks for a bit are 115200 baud at 25 MHz\ncell 217\n{line} {signal} {front}{letters[1:]}{behind}\n")
        if signal == "txd":
            (a.directory / f"{name}_printed.txt").write_text(f"{head}# the levels as they are printed, four clocks for each clock of the test\ncell 4\n{line} {signal} {front}{printed[1:]}{behind}\n")
        if name in ("tx_5n1", "tx_6n2", "tx_7e1", "tx_9n1"):
            (wire / f"{name}.txt").write_text(f"{head}# for two chips and one wire, eight clocks for a bit\ncell 8\n{line} {signal} {letters[1:]}\n")
        if name == "tx_two_6n1":                                         # its first frame, with one stop bit and one bit of rest
            first = letters[1:].split("---_")[0] + "--"
            (wire / "txrx_6n1.txt").write_text(f"{head}# the first of its two frames, for two chips and one wire, eight clocks for a bit\ncell 8\n{line} {signal} {first}\n")


if __name__ == "__main__":
    sys.exit(main())
