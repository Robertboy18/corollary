#!/usr/bin/env python3
"""Does theorems.py catch missing or changed results?

    test_theorems.py

The files of the sample are other people's and not in this repository. So this makes 1,500 small
ones, with their tables, in a directory of its own, and copies the scripts there. Each file has what
pioasm would print for it, or something that pioasm would refuse, and a shell script takes the place
of pioasm. It can also play a pioasm that is killed, or one that can't open its file. Then one thing
is wrong at a time, and theorems.py has to fail and say what it is. If nothing is wrong, it has to
pass. Lean is the real one, so this needs `lake build Pio` in lean/.
"""
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIOASM = """#!/bin/sh
# pioasm -o json FILE
read -r line < "$3"
case $line in
  "{"*) cat "$3";;
  killed*) kill -s KILL $$;;
  closed*) echo "cannot open $3" >&2; exit 1;;
  *) echo "$3: syntax error" >&2; exit 1;;
esac
"""


def program(name, source, **changes):
    """A program from tools/pio, as pioasm prints it, with these fields changed."""
    printed = json.loads((ROOT / "tools/pio/pioasm" / f"{source}.json").read_text())["programs"]
    return {**next(p for p in printed if p["name"] == name), **changes}


def main():
    """Make the files, and run theorems.py on each case."""
    with tempfile.TemporaryDirectory() as top:
        top = pathlib.Path(top)
        here, sources, out = top / "tools/pio_random", top / "files", top / "out"
        here.mkdir(parents=True)
        sources.mkdir()
        (top / "lean").symlink_to(ROOT / "lean")
        shutil.copy(ROOT / "tools/pio2corollary.py", top / "tools")
        shutil.copy(HERE / "sample.py", here)
        (top / "pioasm").write_text(PIOASM)
        (top / "pioasm").chmod(0o755)

        def put(k, programs, word="refused"):
            """Write file `k` with these programs, or without any and with this word for pioasm.
            Returns its row in files.tsv."""
            data = f"{word} {k}\n".encode() if programs is None else json.dumps({"file": k, "programs": programs}).encode() + b"\n"
            blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
            (sources / f"{blob}.pio").write_bytes(data)
            return [blob, "someone/something", f"{k}.pio"]

        # one program for each kind of row, one official example, a file with two copies, 92 files that pioasm refuses, and copies of the first program
        tx, rx, i2c, placed = program("uart_tx", "uart_tx"), program("uart_rx_mini", "uart_rx"), program("i2c", "i2c"), program("manchester_tx", "manchester_encoding", origin=2)
        official = program("ws2812", "ws2812")
        files = [put(k, ps) for k, ps in enumerate([[tx], [rx], [i2c], [placed], [official], [tx, official], *[None] * 92, *[[tx]] * 1402])]
        refused, copy = 50, 700
        results = [[files[k][0], p["name"], len(p["instructions"]), loads] for k, p, loads in ((0, tx, "yes"), (1, rx, "yes"), (2, i2c, "yes"), (3, placed, "no"))]
        table = [[*files[k], p["name"], len(p["instructions"]), says] for k, p, says in ((0, tx, "no condition on the run"), (1, rx, "the run has to be steady"),
                                                                                       (2, i2c, "none: address 16 runs data as an instruction"))]
        (here / "official.json").write_text(json.dumps([[i["hex"] for i in official["instructions"]]]))
        script = (HERE / "theorems.py").read_text()

        def run(files=files, results=results, table=table, change=None, runs=1):
            """Run theorems.py with these tables, and with `change` in its text. Returns the exit
            code and the output of each run, and the tables that aren't the same afterwards."""
            text = script
            if change:
                assert script.count(change[0]) == 1, change[0]
                text = script.replace(*change)
            (here / "theorems.py").write_text(text)
            tables = {name: "".join("\t".join(map(str, r)) + "\n" for r in rows) for name, rows in (
                ("files.tsv", [["blob", "repository", "path"], *files]), ("results.tsv", [["blob", "program", "words", "loads"], *results]),
                ("theorems.tsv", [["blob", "repository", "path", "program", "words", "theorem"], *table]))}
            for name, rows in tables.items():
                (here / name).write_text(rows)
            shutil.rmtree(out, ignore_errors=True)
            said = []
            for _ in range(runs):
                r = subprocess.run([sys.executable, str(here / "theorems.py"), str(sources), str(out), "--files", "1"], capture_output=True, text=True,
                                   env={**os.environ, "PIOASM": str(top / "pioasm")})
                said.append((r.returncode, (r.stdout + r.stderr).strip()))
            return said, [name for name, rows in tables.items() if (here / name).read_text() != rows]

        without = lambda rows, k: rows[:k] + rows[k + 1:]
        instead = lambda k, row: files[:k] + [row] + files[k + 1:]
        gone, other = put(3001, [tx]), put(3002, [tx])
        (sources / f"{gone[0]}.pio").unlink()
        (sources / f"{other[0]}.pio").write_text("{}\n")
        cases = [
            ("nothing", {}, None),
            ("a file that pioasm refuses is not in files.tsv", dict(files=without(files, refused)), "files.tsv has 1,499 entries with 1,499 different files, and the sample has 1,500"),
            ("a file with only copies is not in files.tsv", dict(files=without(files, copy)), "files.tsv has 1,499 entries with 1,499 different files, and the sample has 1,500"),
            ("a file is in files.tsv twice, and another one is not", dict(files=instead(copy, files[copy + 1])), "files.tsv has 1,500 entries with 1,499 different files, and the sample has 1,500"),
            ("pioasm refuses one more", dict(files=instead(copy, put(3003, None))), "pioasm refuses 93 of the files, and it has to be 92"),
            ("pioasm refuses one less", dict(files=instead(refused, put(3004, [tx]))), "pioasm refuses 91 of the files, and it has to be 92"),
            ("pioasm is killed at a file that it refuses", dict(files=instead(refused, put(3006, None, "killed"))), "with signal 9, and that is no refusal"),
            ("pioasm can't open a file that it refuses", dict(files=instead(refused, put(3007, None, "closed"))), "with exit code 1, and that is no refusal"),
            ("a file has no program", dict(files=instead(copy, put(3005, []))), "1 of the files have no program"),
            ("a file is not there", dict(files=instead(copy, gone)), "is missing or has another content, run fetch.py"),
            ("a file has another content", dict(files=instead(copy, other)), "is missing or has another content, run fetch.py"),
            ("a program is not in results.tsv", dict(results=without(results, 1)), "these are not the programs in results.tsv, or the converter does not accept the same ones"),
            ("Lean does not accept a theorem", dict(change=("why = reason(words)", "why = None")), "GitHub0.lean: NOT ACCEPTED"),
            ("a theorem is not in the Lean file", dict(change=('lines.append(f"theorem exactly', 'lines.append(f"-- theorem exactly')), "GitHub0.lean: NOT ACCEPTED"),
            ("a program is not in theorems.tsv, two runs", dict(table=without(table, 1), runs=2), "is another table than the committed theorems.tsv, which stays as it is"),
        ]
        bad = 0
        for what, wrong, says in cases:
            said, changed = run(**wrong)
            good = not changed and all(code == bool(says) and (says or "a theorem for 2: 1 without a condition") in text for code, text in said)
            bad += not good
            print(f"{'ok' if good else 'NOT OK'}: what is wrong: {what}; theorems.py: " + ", then: ".join(f"exit {code}, {text.splitlines()[-1]}" for code, text in said)
                  + (f"; it has written {', '.join(changed)}" if changed else ""), flush=True)
    sys.exit(f"theorems.py is wrong about {bad} of them" if bad else 0)


if __name__ == "__main__":
    main()
