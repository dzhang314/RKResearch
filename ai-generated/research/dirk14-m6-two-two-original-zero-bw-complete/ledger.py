#!/usr/bin/env python3
"""Cold replay of the fixed chronological gates on the transferred interface."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
mode=argv[1]
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
lines=(here/"PINNED.tsv").read_text().splitlines()
for i, line in enumerate(lines[1:]):
    name, expected=line.split("\t")
    folder=next(r/name for r in roots if (r/name/"SHA256SUMS").exists() and
                sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==expected)
    if i == 0:
        args=[mode]
    elif i == 1:
        args=[]
    elif i in (2,3,4):
        args=["both" if mode=="direct" else "stdlib"]
    elif i == 5:
        args=["both",mode]
    else:
        raise AssertionError(i)
    out=run(["bash",str(folder/"replay.sh"),*args],check=True,capture_output=True).stdout
    assert out == (folder/"replay.txt").read_bytes(),name
    print(name,"exact gates matched",sha256(out).hexdigest(),flush=True)
