#!/usr/bin/env python3
"""Four untouched high samples for every possible omitted proper fixed label."""
import ast
from hashlib import sha256
from math import comb
from os import environ, pathsep
from pathlib import Path

here=Path(__file__).resolve().parent
name="dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
d=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
       and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
program=ast.parse((d/"gate.py").read_text())
assert isinstance(program.body[-1],ast.For)
program.body.pop()
exec(compile(program,str(d/"gate.py"),"exec"))

def leg(n):
    return tuple((-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1))
H=tuple(a+b for a,b in zip(leg(6)+(0,),leg(7)))
for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%a for a in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if at(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*a) for a in hull(roots))==tuple(a%p for a in D)
    vals=[]
    for rho in roots:
        r=tuple(t for t in roots if t!=rho)
        P=hull(r)
        T={t:primitive((0,)+P,t) for t in r}
        assert all(map(red,T.values()))
        for theta in r:
            selected=tuple(t for t in r if t!=theta)
            U=interp(selected,tuple(scale(at(H,t),T[t]) for t in selected))
            row=tuple(map(red,U[2:]))
            assert all(row), (p,rho,theta,row)
            vals.append(row)
    assert len(vals)==30
    print(p,"30 actual omitted fixed roots; degree-two and degree-three products",
          *(prod(col)%p for col in zip(*vals)))
