#!/usr/bin/env python3
"""Run the actual two-pole fifth certificates from the exact window arithmetic."""
from pathlib import Path
from os import environ,pathsep
from sys import argv
from runpy import run_path
from hashlib import sha256
here=Path(__file__).resolve().parent
n="dirk14-m6-one-two-live-bw-affine-h2-two-fixed-poles-no-unit-window"
pins=dict(x.split("\t") for x in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([],["direct"])
dirs=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
p=next(Path(d)/n for d in dirs if (Path(d)/n/"SHA256SUMS").is_file()
       and sha256((Path(d)/n/"SHA256SUMS").read_bytes()).hexdigest()==pins[n])
argv[:]=[str(p/"gate.py"),"fifth"]+argv[1:]
run_path(argv[0],run_name="__main__")
