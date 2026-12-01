#!/usr/bin/env python3
"""Fixed proper third-law coverage, followed by the exact paid fourth/fifth scalar leaves."""
from hashlib import sha256
from itertools import combinations
from math import prod,isqrt
from os import environ,pathsep
from pathlib import Path
from runpy import run_path

D=(1,-27,225,-825,1485,-1287,429)
def ev(P,x,p):
    r=0
    for k in reversed(P): r=(r*x+k)%p
    return r
def law(a,b,c): return c*(a*a+b*b-4*a*b)+a*b*(a+b)
for p in (1237,1361,202751,202987):
    assert 429%p and all(p%j for j in range(2,isqrt(p)+1))
    R=tuple(r for r in range(p) if ev(D,r,p)==0)
    assert len(R)==6 and 0 not in R and 1 not in R
    A=[law(x,y,z)%p for z in (*R,1) for x,y in combinations([r for r in (*R,1) if r!=z],2)]
    B=[(24*x*y-5*(x+y)**2)%p for x,y in combinations(R,2)]
    C=[(10*x*x-12*x*y+3*y*y)%p for x in R for y in R if x!=y]
    assert [len(s) for s in (A,B,C)]==[105,15,30]
    assert all(all(s) for s in (A,B,C))
    print(f"{p}: 105 fixed proper triples, zero-third exclusions 15/30, products {[prod(s)%p for s in (A,B,C)]}",flush=True)

here=Path(__file__).resolve().parent
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
for tag in ("dirk14-m4-zero-pool-clean-chronology","dirk14-m4-rank-three-zero-pool-fifth-exclusion"):
    root=next(r/tag for r in roots if (r/tag/"SHA256SUMS").is_file()
          and sha256((r/tag/"SHA256SUMS").read_bytes()).hexdigest()==pins[tag])
    src=root/"replay.py"
    entries={f.removeprefix("*"):h for h,f in
            (line.split(maxsplit=1) for line in (root/"SHA256SUMS").read_text().splitlines())}
    assert sha256(src.read_bytes()).hexdigest()==entries["replay.py"]
    print("Exact independent scalar leaf:",tag,flush=True)
    run_path(str(src),run_name="__main__")
