#!/usr/bin/env python3
"""Check the fixed proper pole is separated from every candidate in its own embedding."""
from fractions import Fraction as F
from pathlib import Path
import contextlib, io, os, runpy, sys
from hashlib import sha256

assert sys.argv[1:] in (["fast"],["direct"])
mode=sys.argv[1]
here=Path(__file__).resolve().parent
name="dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-poles-bilateral-exclusion"
table=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep)
folder=next(Path(r)/name for r in roots if (Path(r)/name/"SHA256SUMS").is_file()
    and sha256((Path(r)/name/"SHA256SUMS").read_bytes()).hexdigest()==table[name])
orig=sys.argv[:]
sys.path.insert(0,str(folder))
sys.argv=[str(folder/"gate.py"),mode]
try:
    with contextlib.redirect_stdout(io.StringIO()):
        s=runpy.run_path(str(folder/"gate.py"))
finally:
    sys.argv=orig
    sys.path.pop(0)
gap=F(1,200) if mode=="direct" else s["val"](F(1,200))
for j,(group,poles) in enumerate(zip(s["groups"],s["sets"],strict=True),1):
    a=s["center"](group["a"],s["ra"])
    assert all(s["sep"](a,w)>gap for w in poles)
    print(f"Embedding {j}: {len(poles)} certified necessary pole intervals, each at distance >1/200 from its own fixed proper root.",flush=True)
print("All six original fixed roots covered; an unheaded formal pole genuinely read in both early banks cannot be deferred past the fourth detection in either.")
