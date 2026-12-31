#!/usr/bin/env python3
"""Run `draw` and check the generated proofs in Lean.

    judge.py <picture or directory>... <output> [--link] [--jobs N] [--limit SECONDS]

`draw` reads a drawing of a waveform and writes a program for the chip, in a Lean file with a
theorem that says that the pins show this waveform. We don't trust the tool, and we don't trust what
its file says about itself either. So for each picture this script writes a second Lean file. It
includes the picture file, states the theorem again, and proves it with the theorem of the tool. If
the tool has misread the picture, has taken another file or has proved something else, Lean rejects
it. It also rejects a file of the tool that has an axiom of its own.

The outcome goes to results.tsv, one row for each picture: the family, the verdict (pass, refused,
failed), the size of the program, the number of runs in one evaluation and how many combinations
they cover, the seconds that Lean needed, the reason if there is no theorem, and what we know about
many frames. That last column says `wires` if one picture can follow the other whenever the wires
bring it, or `word` with two numbers of clocks. For example, `word 2853/3039` means that the picture
has 3,039 clocks, with its breaks at their shortest, and that at least the first 2,853 are over
before the next frame can change a pin, even if the host sends one word right after the other once
the machine is on. Lean checks both numbers. The first one is a lower bound, and there may be a
better one.

--link is about two chips. `draw link` looks for a program for each end of the wires, and the
theorem says that every payload bit of the picture is in what one host sends and in what the other
host gets. The table is links.tsv then, with the size of both programs. If a line is open in the
first column, the tool takes it as low there and writes a picture file of its own. The column
`picture` says so, and this script checks that nothing else has changed. If there's a number in the
column `clocks`, the same is proved for two chips with a clock of their own, as long as the speeds
of the two clocks differ by no more than this.

It ends with an error if a picture has no theorem or a directory has no picture. A picture can also
pass and still lose a part of its result, for example the theorem about many frames. So compare the
table with the committed one, without the seconds, as `.github/workflows/lean.yaml` does. Run
`lake build draw Wave` first.
"""
import argparse
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys
import time

LEAN = pathlib.Path(__file__).resolve().parents[2] / "lean"
KEYS = ["picture", "family", "verdict", "words", "runs", "covers", "seconds", "reason", "frames"]
LINK_KEYS = ["name", "picture", "verdict", "sender", "listener", "covers", "clocks", "seconds", "reason"]
LETTERS = "abcdefghijklmnopqrstuvwxyz012345"

CHECK = """import Corollary.Axioms.Check
import {name}

open Wave

-- if the statements are not the same, Lean should say so and not start to read two pictures
attribute [local irreducible] Says

/-- The picture file. -/
def picture : String := include_str "{picture}"

/-- From reset the program shows what the file says. -/
theorem on_pins : ∃ c ws, Says picture [c] fun l => ∀ x ∈ l, x.OnPins ws := ⟨_, _, Drawn.{name}.on_pins⟩

{frames}run_cmd Corollary.Axioms.check `{name} [{names}] [`Rtl]
"""
FRAMES = {
    "": "",
    "word": """/-- It has {clocks} clocks{breaks}.  Every word with a payload that the host sends once the machine is on gives it again, as far as the session goes, if no word is lost and
all inputs are high until the machine is on and fit the picture in each frame.  In every session at least its first {whole} clocks are over before the next frame can change a pin. -/
theorem frames : ∃ c ws T div, Says picture [c] fun l => (∀ x ∈ l, x.d.clocks (fun _ => 0) = {clocks}) ∧ ∀ x ∈ l, x.Repeats ws T div {whole} :=
  ⟨_, _, _, _, (Drawn.{name}.reads.one (by decide +kernel)).and Drawn.{name}.frames⟩

""",
    "wires": """/-- It may come again and again. -/
theorem frames : ∃ c ws, Says picture [c] fun l => Hears l ws 0 1 := ⟨_, _, Drawn.{name}.frames⟩

"""}

ARRIVES = """import Corollary.Axioms.Check
import {name}

open Wave

attribute [local irreducible] Says

/-- The picture file. -/
def picture : String := include_str "{picture}"

/-- Two chips on the wires that the file shows.  Every payload bit that stands in the file is in a word of the one host, and all of these arrive at the other one. -/
theorem arrives : ∃ c wa wb lead rx, Says picture [c] fun l => (∀ x ∈ l, ∀ i ∈ [{bits}], i ∈ bitsIn x.tx) ∧ ∀ x ∈ l, x.Arrives wa wb lead rx :=
  ⟨_, _, _, _, _, ({space}.reads.one (by decide +kernel)).and {space}.arrives⟩

{apart}run_cmd Corollary.Axioms.check `{name} [{names}] [`Rtl]
"""
APART = """/-- The same for two chips with a clock of their own.  The sender's clock runs at {low} to {high} thousandths of the speed of the listener's. -/
theorem arrives_apart : ∃ c wa wb lead rx, Says picture [c] fun l => (∀ x ∈ l, ∀ i ∈ [{bits}], i ∈ bitsIn x.tx) ∧ ∀ x ∈ l, x.ArrivesApart wa wb lead {low} {high} 1000 rx :=
  ⟨_, _, _, _, _, ({space}.reads.one (by decide +kernel)).and {space}.arrives_apart⟩

"""


def call(cmd, limit, path=None):
    """The exit code and the output of a command, or -1 if it takes too long."""
    env = {**os.environ, "LEAN_PATH": str(path)} if path else None
    try:
        p = subprocess.run(cmd, cwd=LEAN, capture_output=True, text=True, timeout=limit, env=env)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return -1, f"no answer in {limit} s"


def accept(out, name, stem, again, limit):
    """Let Lean check the file of the tool, and then `again`, the file that states its theorems once
    more. Returns the verdict, the seconds and the reason."""
    start = time.time()
    code, text = call(["lake", "env", "lean", f"--root={out}", "-o", str(out / f"{name}.olean"), str(out / f"{name}.lean")], limit)
    if code == 0:
        (out / f"{name}.says.lean").write_text(again)
        code, more = call(["lake", "env", "lean", str(out / f"{name}.says.lean")], limit, out)
        text += more
        # each of the two files ends with an axiom check, and its report shows that Lean got there
        if text.count("axiom check under") != 2:
            code = 1
    (out / f"{stem}.check").write_text(text)
    (out / f"{name}.olean").unlink(missing_ok=True)
    good = code == 0 and "error" not in text and "sorry" not in text
    return dict(seconds=f"{time.time() - start:.0f}", verdict="pass" if good else "failed", reason="" if good else " ".join(text.split())[:200])


def judge(picture, out, limit):
    """The row of the table for one picture."""
    row = dict.fromkeys(KEYS, "")
    family = re.search(r"family (\w+)", picture.read_text())
    row.update(picture=picture.stem, family=family.group(1) if family else "", verdict="refused")
    code, text = call([str(LEAN / ".lake/build/bin/draw"), "prove", str(picture), "-o", str(out)], limit)
    (out / f"{picture.stem}.log").write_text(text)
    if code != 0:
        m = re.search(r"no program: (.*)", text)
        row["reason"] = m.group(1) if m else (text.strip().splitlines() or ["no output"])[-1]
        return row
    row["words"] = re.search(r"(\d+) of 32 words", text).group(1)
    row["runs"], row["covers"] = re.search(r"checked: (\d+) runs in one cover (2\^\d+)", text).groups()
    m = re.search(r"(?m)^frame after frame: (?:.* (\d+) of the (\d+) clocks|when the picture is over)", text.replace(",", ""))
    whole, clocks = m.groups() if m else (None, None)
    kind = "" if not m else "word" if whole else "wires"
    row["frames"] = f"word {whole}/{clocks}" if whole else kind
    name = pathlib.Path(re.search(r"wrote (.*)\.lean", text).group(1)).name
    names = ["``on_pins"] + ["``frames"] * bool(kind)
    breaks = ", with its breaks at their shortest" if re.search(r"(?m)^\s*(in|out|pull)\s[^#\n]*:", picture.read_text()) else ""
    again = CHECK.format(name=name, picture=picture, frames=FRAMES[kind].format(name=name, whole=whole, clocks=clocks, breaks=breaks), names=", ".join(names))
    row.update(accept(out, name, picture.stem, again, limit))
    return row


def page(text, closed=False):
    """What a file with one picture says, as words, with the cells of a line in one piece and
    without its name. With `closed`, a `?` in the first column counts as low."""
    words = [w for line in text.splitlines() if (w := line.split("#")[0].split())]
    cells = [w[:2] + ["".join(w[3:])] if len(w) > 3 else w for w in words]
    return [w[:2] + ["_" + w[2][1:]] if closed and len(w) > 2 and w[2][0] == "?" else w for w in cells]


def link(picture, out, limit):
    """The row of the table for one picture between two chips."""
    row = dict.fromkeys(LINK_KEYS, "")
    row.update(name=picture.stem, picture="as it is", verdict="refused")
    code, text = call([str(LEAN / ".lake/build/bin/draw"), "link", str(picture), "-o", str(out)], limit)
    (out / f"{picture.stem}_link.log").write_text(text)
    if code != 0:
        m = re.search(r"no (?:other end|program that \w+ (?:to )?it): .*", text)
        row["reason"] = m[0] if m else (text.strip().splitlines() or ["no output"])[-1]
        return row
    row["sender"], row["listener"] = (str(len(re.findall(r"(?m)^\d\d [0-9a-f]{4}  ", part))) for part in text.split("\nthe listener\n"))
    row["covers"] = "2^" + re.search(r" per cell.*, (\d+) payload bits", text)[1]
    name = pathlib.Path(re.search(r"wrote (.*)\.lean", text)[1]).name
    space = re.search(r"(?m)^namespace (Drawn\.\S+)", (out / f"{name}.lean").read_text())[1]
    said = page(picture.read_text(), closed=True)
    if said != page(picture.read_text()):
        row["picture"], picture = "first column low", out / f"{name}.txt"
        if page(picture.read_text()) != said:
            row.update(verdict="failed", reason=f"{picture.name} is not the picture with its first column low")
            return row
    bits = ", ".join(map(str, sorted({LETTERS.index(c.lower()) for w in said if len(w) > 2 for c in w[2] if c.isalnum()})))
    clocks = re.search(r"also for two clocks that differ by at most ([\d.]+) %", text)
    far = round(float(clocks[1]) * 10) if clocks else 0
    row["clocks"] = clocks[1] + " %" if clocks else ""
    apart = APART.format(low=1000 - far, high=1000 + far, bits=bits, space=space) if clocks else ""
    names = "``arrives, ``arrives_apart" if clocks else "``arrives"
    row.update(accept(out, name, name, ARRIVES.format(name=name, space=space, picture=picture, bits=bits, apart=apart, names=names), limit))
    return row


def main():
    """Judge all pictures, write the table, and end with an error if one of them has no theorem."""
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("pictures", type=pathlib.Path, nargs="+")
    ap.add_argument("output", type=pathlib.Path)
    ap.add_argument("--link", action="store_true", help="two chips, one at each end of the wires")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--limit", type=int, default=1800, help="seconds for each call of the tool and of Lean")
    a = ap.parse_args()
    out = a.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    pictures = []
    for p in a.pictures:
        found = sorted(p.resolve().glob("*.txt")) if p.is_dir() else [p.resolve()]
        if not found:
            sys.exit(f"no picture in {p}")
        pictures += found
    rows, keys = [], LINK_KEYS if a.link else KEYS
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for row in pool.map(lambda p: (link if a.link else judge)(p, out, a.limit), pictures):
            rows.append(row)
            print("\t".join(row[k] for k in keys), flush=True)
    (out / ("links.tsv" if a.link else "results.tsv")).write_text("\n".join("\t".join(r) for r in [keys] + [[row[k] for k in keys] for row in rows]) + "\n")
    for v in ("pass", "refused", "failed"):
        print(f"{v}: {sum(r['verdict'] == v for r in rows)} of {len(rows)}")
    sys.exit(any(r["verdict"] != "pass" for r in rows))


if __name__ == "__main__":
    main()
