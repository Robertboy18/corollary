#!/usr/bin/env python3
"""Fetch the GitHub files listed in files.tsv by hash.

    fetch.py DIR

They are other people's work under many licences, so we don't keep them in this repository. This
uses `gh api` and only reads. Every file is compared with its hash, even if it was there already. If
one is missing at the end or has other content, this ends with an error.
"""
import base64, collections, pathlib, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from sample import FILES, intact, path

out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)

def get(row):
    """Fetch one file, unless it's there. Returns what happened, in words."""
    f = path(out, row)
    if intact(f): return "already there"
    r = subprocess.run(["gh", "api", f"repos/{row['repository']}/git/blobs/{row['blob']}", "--jq", ".content"], capture_output=True, text=True)
    if r.returncode: return "failed"
    f.write_bytes(base64.b64decode(r.stdout)); return "fetched" if intact(f) else "another content"

with ThreadPoolExecutor(4) as ex: count = collections.Counter(ex.map(get, FILES))
print(dict(count)); sys.exit(count["failed"] + count["another content"] > 0)
