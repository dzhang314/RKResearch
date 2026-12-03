#!/usr/bin/env python3
"""Replay the independent proper-headless endpoints in the selected mode."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv

here=Path(__file__).resolve().parent
roots=tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
assert argv[1:] in ([],["direct"])
n=0
for line in (here/"PINNED.tsv").read_text().splitlines()[1:]:
    folder,pin=line.split("\t")
    if "-invariant-proper-headless-" not in folder:
        continue
    p=next(r/folder for r in roots if (r/folder/"SHA256SUMS").is_file()
           and sha256((r/folder/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    out=run(["bash","replay.sh",*argv[1:]],check=True,cwd=p,capture_output=True).stdout
    assert out==(p/"replay.txt").read_bytes(), folder
    print(f"Verified canonical endpoint receipt: {folder}")
    n+=1
assert n==10
print("Exact join: proper headless a exhausted; headed affine pole not included.")
