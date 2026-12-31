"""Summarize Verilator’s --coverage files as a table.

usage: summary.py [--all] <coverage.dat> [more .dat files, merged]

Verilator counts four kinds of points: statements (`v_line`), branches of `if` and `case`
(`v_branch`), terms of conditions (`v_expr`) and the single bits of signals (`v_toggle`). A point is
covered if its count is above zero. The chip has three state machines and six FIFOs made from the
same source lines, so a point of the source counts as covered if any of them covers it. For
`corollary_sm.sv` there is also a row for each of the three machines alone.

The table has a row for each source file. After it come the statements, branches and conditions that
nothing has reached, each with its source line, and then the bits that never change, by signal. With
`--all` that last list isn't cut short.
"""

import re
import sys
from collections import defaultdict
from pathlib import Path

KINDS = [("v_line", "line"), ("v_branch", "branch"), ("v_expr", "expression"), ("v_toggle", "toggle")]


def points(paths):
    """(kind, file, line, column, comment, hierarchy, count) for every point in the files."""
    for path in paths:
        for row in open(path, errors="replace"):
            if not row.startswith("C '"):
                continue
            body, count = row[3:].rsplit("' ", 1)
            d = dict(kv.split("\x02", 1) for kv in body.split("\x01") if "\x02" in kv)
            yield (d["page"].split("/")[0], d["f"], int(d["l"]), int(d["n"]), d.get("o", ""),
                   d.get("h", ""), int(count))


def pct(hit, total):
    """"hit/total" with the percentage."""
    return f"{hit}/{total} ({100.0 * hit / total:.1f}%)" if total else "0/0"


def ranges(bits):
    """Bit numbers as ranges, for example [0, 1, 2, 5] as '0-2,5'."""
    out = []
    for b in sorted(bits):
        if out and out[-1][1] == b - 1:
            out[-1][1] = b
        else:
            out.append([b, b])
    return ",".join(str(a) if a == b else f"{a}-{b}" for a, b in out)


def main(argv):
    """Read the files, add up what they have in common, and print the table and the lists."""
    full = "--all" in argv
    paths = [a for a in argv if not a.startswith("--")]
    if not paths:
        sys.exit(__doc__)

    union = defaultdict(int)                          # (kind, file, line, column, comment) -> largest count
    inst = defaultdict(lambda: defaultdict(int))      # the same for each instance
    for kind, f, line, col, comment, hier, count in points(paths):
        key = (kind, f, line, col, comment)
        union[key] = max(union[key], count)
        inst[hier][key] = max(inst[hier][key], count)

    files = sorted({k[1] for k in union if "/src/" in k[1]}, key=lambda f: Path(f).name)
    print("| source | " + " | ".join(name for _, name in KINDS) + " |")
    print("|---|" + "---|" * len(KINDS))

    def row(label, table, f):
        cells = []
        for kind, _ in KINDS:
            sel = [c for k, c in table.items() if k[0] == kind and k[1] == f]
            cells.append(pct(sum(c > 0 for c in sel), len(sel)))
        print(f"| {label} | " + " | ".join(cells) + " |")

    total = {k: c for k, c in union.items() if k[1] in files}
    for f in files:
        row(Path(f).name, union, f)
        if Path(f).name == "corollary_sm.sv":
            for hier in sorted(h for h in inst if h.endswith("u_sm")):
                row(f"&nbsp;&nbsp;{hier.split('.')[-2]} alone", inst[hier], f)
    cells = []
    for kind, _ in KINDS:
        sel = [c for k, c in total.items() if k[0] == kind]
        cells.append(pct(sum(c > 0 for c in sel), len(sel)))
    print("| all of src/ | " + " | ".join(cells) + " |")

    print("\nUncovered statements, branches and condition terms:")
    src = {}
    for (kind, f, line, col, comment), count in sorted(total.items(), key=lambda kv: (Path(kv[0][1]).name, kv[0][2], kv[0][3], kv[0][0])):
        if count or kind == "v_toggle":
            continue
        if f not in src:
            src[f] = Path(f).read_text().splitlines()
        text = src[f][line - 1].strip() if line <= len(src[f]) else ""
        print(f"  {Path(f).name}:{line}:{col} {dict(KINDS)[kind]} [{comment}]  {text[:90]}")

    print("\nUncovered toggle bits (no instance toggles them):")
    sig = defaultdict(list)
    for (kind, f, line, col, comment), count in total.items():
        if kind == "v_toggle" and not count:
            m = re.fullmatch(r"(.*?)((?:\[\d+\])*)", comment)
            name, idx = m.group(1), re.findall(r"\d+", m.group(2))
            if len(idx) > 1:                          # a word of an array, then the bit
                name += "".join(f"[{i}]" for i in idx[:-1])
            sig[(Path(f).name, line, name)].append(int(idx[-1]) if idx else 0)
    shown = sorted(sig.items())
    for (fname, line, name), bits in shown if full else shown[:400]:
        print(f"  {fname}:{line} {name}[{ranges(bits)}]" if bits != [0] or "[" in name else f"  {fname}:{line} {name}")
    if not full and len(shown) > 400:
        print(f"  ... {len(shown) - 400} more signals, use --all")


if __name__ == "__main__":
    main(sys.argv[1:])
