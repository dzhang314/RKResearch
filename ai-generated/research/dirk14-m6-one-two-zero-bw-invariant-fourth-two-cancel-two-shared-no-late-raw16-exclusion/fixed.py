#!/usr/bin/env python3
import ast
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from math import comb

here=Path(__file__).resolve().parent
n="dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
rs=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
base=next(r/n for r in rs if (r/n/"SHA256SUMS").is_file()
          and sha256((r/n/"SHA256SUMS").read_bytes()).hexdigest()==pins[n])
prog=ast.parse((base/"gate.py").read_text())
assert isinstance(prog.body[-1],ast.For)
prog.body.pop()
exec(compile(prog,str(base/"gate.py"),"exec"))
assert tuple(sum((-1)**j*comb(k,j)*D[k] for k in range(j,7))
             for j in range(7))==D
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if at(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*v) for v in hull(roots))==tuple(v%p for v in D)
    checks=[]
    for a,b,c in permutations(roots,3):
        U=b*b*c+a*b*b-4*a*b*c+a*a*b+a*a*c
        V=5*b*c-10*a*b-3*c*c+5*a*c
        if direct:
            bb,cc=Q(b,a),Q(c,a)
            f=cc*(bb*bb-4*bb+1)+bb*(bb+1)
            prim=primitive(hull((0,Q(1),bb,cc)),cc)
            U2=red(f*a**3)
            V2=red(prim*60*a**2/cc**3)
            assert (U2,V2)==(red(U),red(V))
        assert red(U) and red(V), (p,a,b,c)
        checks.append((red(U),red(V)))
    assert len(checks)==120
    print(p,"120 ordered fixed triples; two guard products",*(prod(v)%p for v in zip(*checks)))
