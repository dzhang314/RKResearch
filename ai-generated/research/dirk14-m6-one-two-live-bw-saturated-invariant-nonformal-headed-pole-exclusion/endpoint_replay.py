#!/usr/bin/env python3
"""Check the entire canonical scalar chronology receipt in either mode."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv
here = Path(__file__).resolve().parent
folder = "dirk14-m6-one-two-live-bw-saturated-invariant-proper-headless-complete"
pin = "8433d38567e838543a0902d2122f804b0736fd40b713a132f4f29b5671861f97"
roots = tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
assert argv[1:] in ([],["direct"])
p = next(r/folder for r in roots if (r/folder/"SHA256SUMS").is_file() and
         sha256((r/folder/"SHA256SUMS").read_bytes()).hexdigest()==pin)
out=run(["bash","replay.sh",*argv[1:]],check=True,cwd=p,capture_output=True).stdout
assert out==(p/"replay.txt").read_bytes()
print("Complete canonical pure chronology replay byte-matches with its original ten endpoints.")
print("Scope transfer: nonformal headed affine pole, including numerically canceled q.")
