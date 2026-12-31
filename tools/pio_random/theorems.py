#!/usr/bin/env python3
"""Generate a pin-level comparison with the RP2040 spec for each eligible PIO program.

    theorems.py DIR OUT [--jobs 2] [--files 4]

DIR has the files of files.tsv (fetch.py). Every program that tools/pio2corollary.py accepts is
written into a Lean file in OUT by its instruction words, with the general theorem `Pio.runsAlike`
applied to it. Lean's kernel looks at the words and decides whether they meet the condition of the
theorem, so it doesn't matter what this script thinks about a program. A program that looks at no
pin gets a second theorem, `Exactly`, without the condition on the run that `RunsAlike` has. Then
Lean checks the files. The last line of each is the axiom check of our libraries
(`Corollary.Axioms.check`). It needs every one of these theorems by its name, and it fails if one of
them rests on an axiom other than the three of Lean's logic and the certificates in `lean/Rtl`.

This ends with an error in each of these cases:

* files.tsv doesn't have 1,500 files, or one of them is missing or has another hash
* pioasm doesn't refuse exactly 92 of them
* the programs aren't the ones in results.tsv
* Lean doesn't accept a file, or has seen fewer theorems in it than we have written
* the table isn't the same as the committed theorems.tsv

The table goes to OUT as GitHub.tsv. Nothing here writes the committed one, so a second run fails
like the first. test_theorems.py has a case for each of these.

The Lean files have other people's programs in them, so they stay outside the repository, like the
sources. This needs pioasm (tools/build_pioasm.sh) and `lake build Pio` in lean/.
"""
import argparse
import collections
import concurrent.futures
import csv
import pathlib
import re
import subprocess
import sys
import time

from sample import HERE, pio2corollary, programs

ROOT = HERE.parents[1]
HEAD = """import Pio
import Corollary.Axioms.Check
open Pio

namespace GitHub

/-- `RunsAlike` without its condition on the run: for all configurations without autopush and autopull, all start addresses, up to four words in each TX FIFO, every host that
writes, reads and rests in any order but forces no instruction, and every environment, the datasheet says what an RP2040 does with `code`, and the Verilog does the same from reset. -/
def Exactly (code : List (BitVec 16)) (k : Fin 3) : Prop :=
  ∀ c : Fin 3 → Config, (∀ m, (c m).Fits) → (∀ m, (c m).autopush = false ∧ (c m).autopull = false) →
    ∀ (pc : Fin 3 → BitVec 5) (q : Fin 3 → List (BitVec 32)), (∀ m, (q m).length ≤ 4) →
      ∀ acts : List Act, (∀ m w, .access (.force m w) ∉ acts) → ∀ (bypass : BitVec 32) (env : Corollary.Env),
        ∃ r, onBoard {} bypass (asRp2040 (Block.clock c (memory code) (· = k))) (loading q) (.start pc q) acts env = some r ∧
          Plays (host (loadAll c (memory code) pc ++ queue q ++ [switchOn (· = k)]) acts) env r

/-- A program none of whose words looks at a pin meets the condition in every run. -/
theorem exactly {code : List (BitVec 16)} (h : plain code = true) (hp : code.any looksAtPins = false) (k : Fin 3) : Exactly code k :=
  fun c fits off pc q hq acts nf bypass env => by
    have hc : Manual c (memory code) (· = k) := ⟨fits, off, plain_words h, Or.inl ⟨k, fun _ hm => decide_eq_false hm⟩⟩
    obtain ⟨r, h1, h2⟩ := every_on_pins pc hq nf hc bypass env
    exact ⟨r, h1, h2 (plain_steady hp hc pc q nf bypass env)⟩
"""


def reason(words):
    """Why there is no theorem for these words, as Pio.defined and Pio.runsData say it, or None if
    there is one."""
    for a, w in enumerate(words):
        op, dst, src = w >> 13, w >> 5 & 7, w & 7
        if (op, dst) in ((3, 7), (5, 4)):
            return f"address {a} runs data as an instruction"
        if op == 1 and dst & 3 == 3 or op == 2 and dst in (4, 5) or op == 4 and w & 31 or op == 5 and (dst == 3 or w >> 3 & 3 == 3 or src == 4) or op == 6 and dst & 4 or op == 7 and dst not in (0, 1, 2, 4):
            return f"address {a} has a word that the datasheet gives no meaning"
    return None


def looks(w):
    """Does this word look at a pin? The same as `Pio.looksAtPins`: JMP PIN, WAIT GPIO, WAIT PIN, IN
    PINS or a MOV from the pins."""
    op, dst = w >> 13, w >> 5 & 7
    return (op, dst) in ((0, 6), (2, 0)) or op == 1 and dst & 3 < 2 or op == 5 and w & 7 == 0


def lean(f, names):
    """Run Lean on this file, which has the theorems `names`. Returns what is wrong with it (or
    None), the number of certificates that the theorems rest on, and the seconds it took."""
    start = time.time()
    r = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT / "lean", capture_output=True, text=True)
    said = r.stdout + r.stderr
    m = re.search(r"axiom check under (\w+): (\d+) theorems in 1 modules .* depend on no axiom other than .* (\d+) in all\.", " ".join(said.split()))
    good = r.returncode == 0 and "error" not in said and "sorry" not in said and m and m[1] == f.stem and int(m[2]) == len(names) + 1      # and `exactly`
    return None if good else said[:3000] or "it says nothing", int(m[3]) if m else 0, time.time() - start


def main():
    """Write the Lean files, let Lean check them, and compare the table with the committed one."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", type=pathlib.Path)
    ap.add_argument("work", type=pathlib.Path)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--files", type=int, default=4, help="Lean files to write")
    a = ap.parse_args()
    rows, proved, loads = [], [], []
    for row, p in programs(a.dir, a.jobs):
        words = [int(i["hex"], 16) for i in p["instructions"]]
        try:
            pio2corollary.convert(p)
        except pio2corollary.Unsupported:
            loads.append((row["blob"], p["name"], len(words), False))
            continue
        loads.append((row["blob"], p["name"], len(words), True))
        why = reason(words)
        says = f"none: {why}" if why else "the run has to be steady" if any(map(looks, words)) else "no condition on the run"
        rows.append([row["blob"], row["repository"], row["path"], p["name"], len(words), says])
        if not why:
            proved.append(words)
    with open(HERE / "results.tsv", newline="") as f:
        if loads != [(r["blob"], r["program"], int(r["words"]), r["loads"] == "yes") for r in csv.DictReader(f, delimiter="\t")]:
            sys.exit("these are not the programs in results.tsv, or the converter does not accept the same ones")
    a.work.mkdir(parents=True, exist_ok=True)
    size = -(-len(proved) // a.files)
    files, names = [], []
    for k in range(a.files):
        lines, new = [HEAD], []
        for j, words in enumerate(proved[k * size:(k + 1) * size], k * size):
            code = ", ".join(f"0x{w:04x}#16" for w in words)
            lines.append(f"theorem alike{j} : RunsAlike [{code}] (· = 0) := runsAlike (by decide) 0")
            new.append(f"``GitHub.alike{j}")
            if not any(map(looks, words)):
                lines.append(f"theorem exactly{j} : Exactly [{code}] 0 := exactly (by decide) (by decide) 0")
                new.append(f"``GitHub.exactly{j}")
        files.append(a.work.resolve() / f"GitHub{k}.lean")
        names.append(new)
        files[-1].write_text("\n".join([*lines, "", "end GitHub", "", f"run_cmd Corollary.Axioms.check `{files[-1].stem} [{', '.join(new)}] [`Rtl]"]) + "\n")
    good = True
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for f, new, (wrong, certificates, seconds) in zip(files, names, pool.map(lean, files, names)):
            good &= not wrong
            print(f"{f.name}: " + (f"NOT ACCEPTED\n{wrong}" if wrong else f"{len(new)} theorems accepted by Lean in {seconds:.0f} s, on {certificates} certificates of the RTL proof"), flush=True)
    if not good:
        sys.exit(1)
    table = "\n".join("\t".join(map(str, r)) for r in [["blob", "repository", "path", "program", "words", "theorem"], *rows]) + "\n"
    same = table == (HERE / "theorems.tsv").read_text()
    (a.work / "GitHub.tsv").write_text(table)
    count = collections.Counter(r[-1].split(":")[0] for r in rows)
    print(f"{len(rows):,} programs that the converter accepts, a theorem for {len(proved):,}: {count['no condition on the run']} without a condition on the run, "
          f"{count['the run has to be steady']} for runs that are steady; none for {count['none']}")
    if not same:
        sys.exit(f"{a.work / 'GitHub.tsv'} is another table than the committed theorems.tsv, which stays as it is")


if __name__ == "__main__":
    main()
