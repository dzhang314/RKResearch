#!/usr/bin/env python3
"""Fixed primitive at a canceled proper clock with one further omitted proper root."""
import ast
from hashlib import sha256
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

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%a for a in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if at(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*a) for a in hull(roots))==tuple(a%p for a in D)
    vals=[]
    for rho in roots:
        for eta in roots:
            if eta==rho:
                continue
            f=hull((0,)+tuple(t for t in roots if t not in (rho,eta)))
            assert red(at(f,rho)) and red(f[5])==1
            value=red(primitive(f,rho))
            assert value, (p,rho,eta)
            vals.append(value)
    assert len(vals)==30
    print(p,"30 distinct proper canceled pair choices; primitive product",prod(vals)%p)
