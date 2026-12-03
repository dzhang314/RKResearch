#!/usr/bin/env python3
"""Select the regular fifth arithmetic in the exact pinned prior source."""
from pathlib import Path
from os import environ,pathsep
from sys import argv
from runpy import run_path
from hashlib import sha256
here=Path(__file__).resolve().parent
n="dirk14-m6-one-two-live-bw-local-saturated-h3-neutral-pole-fifth"
s=dict(x.split("\t") for x in (here/"PINNED.tsv").read_text().splitlines()[1:])[n]
assert argv[1:] in ([],["direct"])
roots=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
p=next(Path(r)/n for r in roots if (Path(r)/n/"SHA256SUMS").is_file()
       and sha256((Path(r)/n/"SHA256SUMS").read_bytes()).hexdigest()==s)
argv[:]=[str(p/"gate.py"),"regular"]+argv[1:]
run_path(argv[0],run_name="__main__")
