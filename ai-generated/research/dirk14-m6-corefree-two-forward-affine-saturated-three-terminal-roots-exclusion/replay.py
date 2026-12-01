#!/usr/bin/env python3
"""Fresh replay of the only scalar parents used by the three-root affine exit."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from runpy import run_path

here=Path(__file__).resolve().parent
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
environ["RK_M5_INPUT_ROOTS"]=pathsep.join(map(str,roots))
for nick in ("corefree-two-forward-constant-unsaturated-signed-duplicate-exclusion",
             "corefree-fixed-quintic-seven-head-chronology",
             "corefree-affine-reflected-coprime-dual-exclusion",
             "corefree-affine-reflected-active-single-pole-exclusion"):
    tag="dirk14-m6-"+nick
    root=next(r/tag for r in roots if (r/tag/"SHA256SUMS").is_file()
              and sha256((r/tag/"SHA256SUMS").read_bytes()).hexdigest()==pins[tag])
    paths={f.removeprefix("*"):h for h,f in
           (row.split(maxsplit=1) for row in (root/"SHA256SUMS").read_text().splitlines())}
    source=root/"replay.py"
    assert sha256(source.read_bytes()).hexdigest()==paths["replay.py"]
    print("Exact scalar parent:",tag,flush=True)
    run_path(str(source),run_name="__main__")
