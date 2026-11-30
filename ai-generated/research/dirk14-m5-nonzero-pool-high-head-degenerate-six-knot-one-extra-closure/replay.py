#!/usr/bin/env python3
"""The original-chart join and direct replays of both exact endpoints."""
from hashlib import sha256
from itertools import product
from os import environ,pathsep
from pathlib import Path
from subprocess import run
here=Path(__file__).resolve().parent
roots=[Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
seen=[]
for extra0,extraA in product((0,1),repeat=2):
    heads=5+extra0+extraA
    if heads<=5:seen.append((extra0,extraA,"paired"))
    elif heads==6:
        for beforeA in range(5,heads+1):
            seen.append((extra0,extraA,"late-sixth" if beforeA==5 else "six-before-clean"))
    else:
        assert (extra0,extraA,heads)==(1,1,7)
        seen.append((extra0,extraA,"not claimed"))
assert len(seen)==6 and seen[-1]==(1,1,"not claimed")
print("No-extra paired and both single-extra splits dispatched; both-extra explicitly left open.")
for line in (here/"PINNED.tsv").read_text().splitlines()[1:]:
    name,digest=line.split("\t")
    if not (name.endswith("-late-sixth-exclusion") or name.endswith("-six-before-clean-exclusion")):
        continue
    folder=next(r/name for r in roots if (r/name/"SHA256SUMS").exists()
                and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
    run(["bash",str(folder/"replay.sh")],check=True)
