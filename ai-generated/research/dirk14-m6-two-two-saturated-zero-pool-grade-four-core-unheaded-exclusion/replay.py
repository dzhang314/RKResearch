#!/usr/bin/env python3
"""Fixed Jacobi leakage guard and the original strict fifth-grid arithmetic."""
from hashlib import sha256
from math import comb,isqrt,prod
from os import environ,pathsep
from pathlib import Path
from runpy import run_path

D=(1,-27,225,-825,1485,-1287,429)
def L(n,k):
    return (-1)**(n-k)*comb(n,k)*comb(n+k,k) if k<=n else 0
H=tuple(L(5,i)-L(7,i) for i in range(8))
def evalp(f,x,p):
    z=0
    for c in reversed(f): z=(z*x+c)%p
    return z
assert H[0]==0 and sum(H)==0
for p in (1237,1361,202751,202987):
    assert 429%p and all(p%d for d in range(2,isqrt(p)+1))
    R=tuple(r for r in range(p) if evalp(D,r,p)==0)
    assert len(R)==6 and 0 not in R and 1 not in R
    guards=[evalp(H,r,p) for r in R]
    assert all(guards)
    print(f"{p}: all six L5-L7 nonzero fixed proper values; product {prod(guards)%p}",flush=True)

here=Path(__file__).resolve().parent
tag="dirk14-m6-one-reverse-two-forward-zero-pool-invariant-fourth-exclusion"
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
folder=next(r/tag for r in roots if (r/tag/"SHA256SUMS").is_file()
            and sha256((r/tag/"SHA256SUMS").read_bytes()).hexdigest()==pins[tag])
entry={f.removeprefix("*"):h for h,f in
       (row.split(maxsplit=1) for row in (folder/"SHA256SUMS").read_text().splitlines())}
source=folder/"replay.py"
assert sha256(source.read_bytes()).hexdigest()==entry["replay.py"]
run_path(str(source),run_name="__main__")
