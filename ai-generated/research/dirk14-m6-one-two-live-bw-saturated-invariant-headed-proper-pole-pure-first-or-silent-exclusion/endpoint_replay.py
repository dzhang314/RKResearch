#!/usr/bin/env python3
"""Check the complete canonical chronology and fixed scalar positive-diagonal receipts."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv
here = Path(__file__).resolve().parent
roots = tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
assert argv[1:] in ([],["direct"])
for folder,pin in [
    ("dirk14-proper-clean-cardinal-positive-diagonal", "55ed7e84d5de8bb8dcd222ae6fd1553139c5623f6604c46fa0eb4a1d814be9d1"),
    ("dirk14-m6-one-two-live-bw-saturated-invariant-proper-headless-complete", "8433d38567e838543a0902d2122f804b0736fd40b713a132f4f29b5671861f97")]:
    p=next(r/folder for r in roots if (r/folder/"SHA256SUMS").is_file() and
           sha256((r/folder/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    out=run(["bash","replay.sh",*argv[1:]],check=True,cwd=p,capture_output=True).stdout
    assert out==(p/"replay.txt").read_bytes()
    print(f"Canonical exact receipt byte-matches: {folder}")
print("Scope transfer only: the ordinary class must be high-live and precede every actual pure.")
