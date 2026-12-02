#!/usr/bin/env python3
"""Fixed-ordered fifth slope, via a pinned dual-backend exact polynomial engine."""
from itertools import combinations, permutations
from math import prod
from sys import argv
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
name,digest=(here/"PINNED.tsv").read_text().splitlines()[1].split("\t")
old=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
         and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
spec=spec_from_file_location("poly_engine",old/"poly_engine.py")
E=module_from_spec(spec)
spec.loader.exec_module(E)

def prim(nodes):
    q=E.prodpoly(((0,1),)+tuple((-t,1) for t in nodes))
    return (0,)+tuple(E.div(v,k+1) for k,v in enumerate(q))
for p in (202751,202987):
    labels=E.set_prime(p,direct)
    primitive=[]
    for nodes in combinations(labels,4):
        I=prim(nodes)
        primitive.extend(E.at(I,s) for s in labels if s not in nodes)
    assert len(primitive)==30 and all(primitive)
    out=[]
    for a,b,c,r,s in permutations(labels,5):
        ts=(a,b,c,r)
        I=prim(ts)
        theta=tuple((-E.at(I,t)*prod(E.div(s-u,t-u) for u in ts if u!=t))%p for t in ts)
        assert all(theta)
        A,B,C,D=theta
        A=E.div(A,E.div(a**3,6))
        def eqs(X,Y):
            P,p2,p1,U,V,L1=E.opening(a,b,c,r,X,Y)
            R=A*X*Y+B*Y+C*X
            return P,p2*D*D*X*Y-p1*D*R+U*R*R,V*R-D*L1
        out.append((D,*E.two_resultants(eqs,(3,2),(11,7),1,(2,1))))
    assert len(out)==720
    print(p,"720 ordered fifth lifts; 30 unmarked primitives; primitive and fixed guard products",
          prod(primitive)%p,*(prod(v)%p for v in zip(*out)))
