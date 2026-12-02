#!/usr/bin/env python3
"""Fixed two-direction Grade-9 determinant, all six possible pivots."""
import ast
from hashlib import sha256
from math import comb
from os import environ,pathsep
from pathlib import Path

here=Path(__file__).resolve().parent
name="dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
selected=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
d=next(r/name for r in selected if (r/name/"SHA256SUMS").is_file()
       and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
program=ast.parse((d/"gate.py").read_text())
assert isinstance(program.body[-1],ast.For)
program.body.pop()
exec(compile(program,str(d/"gate.py"),"exec"))

def leg(n):
    return tuple((-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1))

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%a for a in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if at(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*a) for a in hull(roots))==tuple(a%p for a in D)
    vals=[]
    for rho in roots:
        R=tuple(t for t in roots if t!=rho)
        P=hull(R)
        T={t:primitive((0,)+P,t) for t in R}
        assert all(map(red,T.values()))
        U,V=(interp(R,tuple(scale(at(leg(j),t)+at(leg(j+1),t),T[t]) for t in R))
             for j in (5,6))
        delta=det(((U[4],V[4]),(U[3],V[3])))
        assert delta,(p,rho)
        vals.append(delta)
    assert len(vals)==6
    print(p,"six fixed pivots; anchored grade-nine two-direction determinant product",prod(vals)%p)
