#!/usr/bin/env python3
"""Fixed three-knot ratio in the two-distinct-pole chart."""
from hashlib import sha256
from itertools import combinations
from math import prod
from os import environ,pathsep
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
source="dirk14-m6-corefree-fixed-quintic-seven-head-chronology"
digest="15520f42c1544bf5f3ae37a505dac2c9730b4a167bada39c5f4d519872a99605"
roots=tuple(Path(x) for x in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep))
folder=next((r/source for r in roots if (r/source/"SHA256SUMS").is_file()
             and sha256((r/source/"SHA256SUMS").read_bytes()).hexdigest()==digest),None)
assert folder is not None
pinned={p:h for h,p in (s.split(maxsplit=1) for s in (folder/"SHA256SUMS").read_text().splitlines())}
assert sha256((folder/"replay.py").read_bytes()).hexdigest()==pinned["replay.py"]
lib=run_path(str(folder/"replay.py"))
A,D,PLACES,full,red,H8=(lib[k] for k in ("Arithmetic","D","PLACES","models","red","H8"))


def values(R,roots,a):
    rs=tuple(x for x in roots if x!=a)
    P=R.hull(rs)
    h=full(R,roots,a)[-1]
    T=R.mul([0,1],P)
    z=[]
    for rho,theta in combinations(rs,2):
        other=tuple(r for r in rs if r not in (rho,theta))
        U=R.hull(other)
        from_rem=R.rem(h,U)
        assert len(from_rem)==3
        direct=sum(R.div(R.ev(H8,r),
                          R.c(R.J(T,r)*R.ev(R.hull(x for x in other if x!=r),r))) for r in other)
        assert R.c(direct)==from_rem[2]
        z.append(from_rem[2])
    return z

for p in PLACES:
    F=A(p)
    rs=tuple(r for r in range(p) if F.ev(D,r)==0)
    assert len(rs)==6 and 0 not in rs and 1 not in rs
    assert F.scale(429,F.hull(rs))==[x%p for x in D]
    out=[]
    for a in rs:
        result=values(F,rs,a)
        assert len(result)==10 and all(result)
        assert result==[red(x,p) for x in values(A(),rs,a)]
        out+=result
    assert len(out)==60
    c=prod(out)%p
    print(f"{p}: 60 omitted-a/unordered-distinct-pole choices; product {c}; "
          f"all 120 ordered choices product {c*c%p}")
