#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Summarize each theorem’s result from tools/antt/run.sh.

    report.py WORK [--tsv FILE]                    the counts per library, and each theorem that is left out, with its cause; in FILE all that are written
    report.py --roots THEOREMS OUT WHAT...         for run.sh: writes the names of these theorems to OUT, and prints their modules

run.sh lets a second proof assistant, AnTT, check our Lean theorems (docs/ANTT.md). A theorem counts
as accepted if a run that ended in PASSED has a translation of it that isn't in the run's
left-out.tsv. Then antt has checked its text, and both kernels of antt-core have checked every item
that it rests on. The table also counts the axioms of `bv_decide` that a translation rests on, by
following the names in the text. There have to be as many as Lean counts for the theorem, without
those of a theorem that has another proof in AnTT (Split.lean).
"""

import json
import re
import sys
from collections import Counter
from pathlib import Path


def rows(path):
    """The lines of a table as lists, or nothing if there is no such file."""
    return [x.split("\t") for x in Path(path).read_text("utf-8").splitlines()] if Path(path).exists() else []


def roots(theorems, out, wanted):
    """The theorems that `wanted` asks for. Each of its entries is a module, X.* for every module
    below X, or a theorem, which brings its parts with it."""
    def takes(x, module, name):
        """Whether the entry `x` asks for this theorem."""
        return x == module or x.endswith(".*") and module.startswith(x[:-1]) or name == x or name.startswith(x + ".")
    wanted = [r for r in rows(theorems) if any(takes(x, r[1], r[2]) for x in wanted)]
    Path(out).write_text("".join(x + "\n" for x in dict.fromkeys(r[2] for r in wanted)), "utf-8")
    print(" ".join(sorted({r[1] for r in wanted})))


def read(run):
    """What one run says about each theorem, by its Lean name: whether it was accepted, and why not,
    or how many given axioms are behind it and which theorems with another proof. Also returns the
    verdict of the run."""
    log = (run / "log").read_text("utf-8", "replace")
    verdict = re.search(r"^PASSED: (\d+) of (\d+) declarations; each kernel checked (\d+) items", log, re.M)
    given = {r[1].rsplit(".", 1)[1] for r in rows(run / "out/given.tsv")}
    uses, lean_of, main = {}, {}, {}
    for path in (run / "out/draft").glob("*.jsonl"):
        with open(path, encoding="utf-8") as f:
            next(f)
            for d in map(json.loads, f):
                uses[d["name"]] = [u[0] for u in d["uses"] + d["term_uses"]]
                lean_of[d["name"]] = d["lean"]
                main.setdefault(d["lean"], d["name"])
    left = {r[1]: r[2] for r in rows(run / "left-out.tsv")}
    failed = {r[3]: f"{r[1]}: {r[2]}" for r in rows(run / "out/fail.tsv")}
    moved = {r[0]: r[1] for r in rows(run / "out/moved.tsv")}

    def cause(name):
        """Why something was left out: follow the names that it uses down to a declaration that antt
        refused or that the translator gave up on."""
        seen = {name}
        while True:
            below = [u for u in uses.get(name, ()) if (u in left or u in failed) and u not in seen]
            if name in failed or not left.get(name, "").startswith("uses ") or not below:
                break
            name = below[0]
            seen.add(name)
        why = "translator, " + failed[name] if name in failed else left.get(name, "not translated")
        return f"{lean_of.get(name) or name}: {why}"

    def place(lean):
        """The declaration that has the proof of a theorem. That's its own, or the one of its only
        user if the proof was written into it."""
        while lean in moved and lean not in main:
            lean = moved[lean]
        return main.get(lean)

    # For each declaration, what is behind it: one bit for each given axiom (a certificate alone
    # doesn't count), and one for each theorem with another proof.
    given = [x for x in uses if x in given and "cert_def" not in x]
    other = [x for x in re.findall(r"^(\S+) has the proof of Split\.", log, re.M) if place(x)]
    own, bits, seen = Counter(), {}, set()
    for i, x in enumerate(given + [place(x) for x in other]):
        own[x] |= 1 << i
    todo = [(x, False) for x in uses]
    while todo:
        x, ready = todo.pop()
        if ready:
            bits[x] = own[x]
            for u in uses[x]:
                bits[x] |= bits.get(u, 0)
        elif x not in seen:
            seen.add(x)
            todo.append((x, True))
            todo += [(u, False) for u in uses[x] if u in uses and u not in seen]

    def behind(name):
        """How many given axioms are behind a declaration, and which theorems with another proof."""
        return sum(bits[name] >> i & 1 for i in range(len(given))), [x for i, x in enumerate(other, len(given)) if bits[name] >> i & 1]

    result = {}
    for lean in (run / "roots.txt").read_text("utf-8").splitlines():
        name = main.get(lean)
        if lean in moved:
            result[lean] = ("inside", moved[lean])
        elif name is None or name in left:
            result[lean] = ("left out", cause(name) if name else next((f"translator, {r[1]}: {r[2]}" for r in rows(run / "out/fail.tsv") if r[0] == lean), "no translation of its own (a proof in a field of a structure is a field in AnTT too)"))
        else:
            result[lean] = ("accepted", behind(name)) if verdict else ("left out", "the run has no verdict")
    for lean, (what, where) in result.items():
        # A small proof that was written into the only theorem that uses it has been checked there.
        if what == "inside":
            ok = verdict and where in main and main[where] not in left
            result[lean] = ("accepted", (None, behind(main[where])[1])) if ok else ("left out", f"written into {where}, which is left out")
    return result, verdict


def main(args):
    """Read all runs, take the best outcome of each theorem, and print the table and what is left
    out."""
    if args[:1] == ["--roots"] and len(args) > 3:
        return roots(args[1], args[2], args[3:])
    if len(args) not in (1, 3) or len(args) == 3 and args[1] != "--tsv":
        sys.exit(__doc__)
    work, best = Path(args[0]), {}
    for run in sorted(p for p in (work / "runs").iterdir() if (p / "log").exists()):
        result, verdict = read(run)
        kept = Counter(x[0] for x in result.values())
        print(f"{run.name}: {len(result)} theorems, {kept['accepted']} accepted; " + (f"passed, {verdict[1]} of {verdict[2]} declarations, {verdict[3]} items per kernel" if verdict else "no verdict"))
        for lean, x in result.items():
            if lean not in best or x[0] == "accepted" != best[lean][0]:
                best[lean] = x
    table, lines, wrong, theorems = {}, [], 0, rows(work / "theorems.tsv")
    in_lean = {r[2]: int(r[4]) for r in theorems}
    for lib, module, lean, kind, certificates, others in theorems:
        what, detail = best.get(lean, ("left out", "in no run"))
        count = table.setdefault((lib, kind), Counter())
        count.update([what])
        other = ""
        if what == "accepted":
            axioms, split = detail
            other = " ".join(split)
            count.update(["given"] * (in_lean[lean] > sum(in_lean[x] for x in split)) + ["other"] * (other != ""))
            if axioms is not None and in_lean[lean] != axioms + sum(in_lean[x] for x in split):
                wrong += 1
                print(f"{lean}: Lean counts {certificates} axioms of bv_decide, the translation {axioms}" + (f", and has another proof of {other}" if other else ""))
        lines.append((lib, module, lean, kind, certificates, what if what == "accepted" else f"{what}: {detail}", other))
    print(f"\n{'':24}{'theorems':>9}{'accepted':>10}{'given axioms':>14}{'other proof':>13}{'left out':>10}")
    for (lib, kind), c in table.items():
        print(f"{lib + ', ' + kind:24}{c['accepted'] + c['left out']:>9}{c['accepted']:>10}{c['given']:>14}{c['other']:>13}{c['left out']:>10}")
    for x in lines:
        if x[5] != "accepted":
            print(f"{x[0]}\t{x[2]}\t{x[3]}\t{x[5]}")
    if len(args) == 3:
        head = ("library", "module", "theorem", "axioms of bv_decide in Lean", "outcome", "other proofs behind it")
        Path(args[2]).write_text("".join("\t".join(x) + "\n" for x in [head] + [x[:3] + x[4:] for x in lines if x[3] == "written"]), "utf-8")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
