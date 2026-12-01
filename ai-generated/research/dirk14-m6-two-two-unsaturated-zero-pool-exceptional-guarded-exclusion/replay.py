#!/usr/bin/env python3
"""Rerun the already paid scalar third/clean/fifth tests at their pinned public bytes."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from runpy import run_path
here=Path(__file__).resolve().parent
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
environ["RK_M5_INPUT_ROOTS"]=pathsep.join(map(str,roots))
tag="dirk14-m6-one-reverse-two-forward-unsaturated-zero-pool-exclusion"
root=next(r/tag for r in roots if (r/tag/"SHA256SUMS").is_file()
          and sha256((r/tag/"SHA256SUMS").read_bytes()).hexdigest()==pins[tag])
src=root/"replay.py"
checks={f.removeprefix("*"):h for h,f in
        (row.split(maxsplit=1) for row in (root/"SHA256SUMS").read_text().splitlines())}
assert sha256(src.read_bytes()).hexdigest()==checks["replay.py"]
run_path(str(src),run_name="__main__")
