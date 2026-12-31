"""Shared PIO sample for fetch.py, compare.py, theorems.py and ../pio_spec/check.py.

files.tsv names each file by the hash that git has for its content. `programs` checks that every
file is there and has its hash, assembles them with pioasm, and gives each distinct program once,
without copies of the official examples. 459 of the 1,500 files give none. pioasm refuses 92 of
them: some need an RP2350, the others have something else that it takes for an error. The other 367
only have copies, of programs in an earlier file of the list or of the official examples.

A file that gives no program could get lost, and the programs would still be the same ones. So all
of this ends with an error if files.tsv doesn't have 1,500 different files, if pioasm doesn't refuse
92 of them, or if one has no program at all. pioasm refuses a file with exit code 1 and a message
that starts with the place of the mistake. If it ends in any other way, for example killed by a
signal, that says nothing about the file, so it's an error too.
"""
import collections
import concurrent.futures
import csv
import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import pio2corollary  # noqa: E402

ENTRIES, REFUSALS = 1500, 92
FILES = list(csv.DictReader(open(HERE / "files.tsv"), delimiter="\t"))
if not len(FILES) == len({row["blob"] for row in FILES}) == ENTRIES:
    sys.exit(f"files.tsv has {len(FILES):,} entries with {len({row['blob'] for row in FILES}):,} different files, and the sample has {ENTRIES:,}")


def path(directory, row):
    """Where this file of files.tsv is in the directory."""
    return directory / (row["blob"] + ".pio")


def intact(f):
    """Is the file there, with the content that its name stands for? Two of the names are SHA-256,
    from a repository that uses it, and the others are SHA-1."""
    if not f.exists():
        return False
    data = f.read_bytes()
    return hashlib.new("sha256" if len(f.stem) == 64 else "sha1", b"blob %d\0" % len(data) + data).hexdigest() == f.stem


def programs(directory, jobs):
    """[(row of files.tsv, program as pioasm gives it)], in the order of files.tsv. This prints what
    became of the files."""
    asm = pio2corollary.find_pioasm()
    if not asm:
        sys.exit("no pioasm: run tools/build_pioasm.sh")
    for row in FILES:
        if not intact(path(directory, row)):
            sys.exit(f"{path(directory, row)} is missing or has another content, run fetch.py")

    def assemble(row):
        """The programs in this file, or None if pioasm refuses it."""
        f = path(directory, row)
        r = subprocess.run([asm, "-o", "json", str(f)], capture_output=True)
        if r.returncode == 1 and r.stderr.startswith(bytes(f)):
            return None
        if r.returncode:
            how = f"signal {-r.returncode}" if r.returncode < 0 else f"exit code {r.returncode}"
            sys.exit(f"pioasm failed at {f} with {how}, and that is no refusal: {r.stderr.decode(errors='replace').strip() or 'it says nothing'}")
        return json.loads(r.stdout)["programs"]
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        found = list(pool.map(assemble, FILES))
    official = {tuple(code) for code in json.loads((HERE / "official.json").read_text())}      # the programs of pico-examples and Pico-PIO-USB
    out, earlier, files = [], set(), collections.Counter()
    for row, ps in zip(FILES, found):
        kinds = set()
        for p in ps or []:
            code = tuple(i["hex"] for i in p["instructions"])
            kind = "official" if code in official else "earlier" if code in earlier else "new"
            kinds.add(kind)
            if kind == "new":
                earlier.add(code)
                out.append((row, p))
        files["refused" if ps is None else "new" if "new" in kinds else " and ".join(sorted(kinds))] += 1
    copies = files["earlier"] + files["official"] + files["earlier and official"]
    print(f"{len(FILES):,} files with the right hash: {files['new']:,} with a new program, {files['refused']} assembler refusals, {copies} with only copies ({files['earlier']} of programs in "
          f"earlier files, {files['official']} of official examples, {files['earlier and official']} of both).  {len(out):,} distinct programs without the official ones", flush=True)
    if files["refused"] != REFUSALS:
        sys.exit(f"pioasm refuses {files['refused']} of the files, and it has to be {REFUSALS}")
    if files[""]:
        sys.exit(f"{files['']} of the files have no program")
    return out
