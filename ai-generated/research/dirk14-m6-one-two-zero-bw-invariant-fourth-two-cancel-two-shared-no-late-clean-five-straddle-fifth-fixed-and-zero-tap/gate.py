#!/usr/bin/env python3
"""Fixed fifth alias, pure-family diagonal, and actual zero-combined-tap residue gates."""
from ast import parse,Module,For
from hashlib import sha256
from itertools import permutations,combinations
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
name,digest=(here/"PINNED.tsv").read_text().splitlines()[1].split("\t")
parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
src=parent/"gate.py"
m=parse(src.read_text(),filename=str(src))
assert isinstance(m.body[-1],For) and not any(isinstance(n,For) for n in m.body[:-1])
M=ModuleType("paid_solitary_contacts")
M.__file__=str(src)
exec(compile(Module(body=m.body[:-1],type_ignores=m.type_ignores),str(src),"exec"),M.__dict__)
A,E,RR=M.A,M.E,M.RR
assert M.direct==direct==A.direct

def contacts(K,R,ts,ds,rest,deg):
    x,G,fs,ls=M.measured(K,R,ts,ds)
    L4,L5,L6=ls
    q5=x*prod(x-t for t in ts)
    Iq=R([K(0)]+[q5[i]/K(i+1) for i in range(q5.degree()+1)])
    if direct:
        J=A.interp(ts,tuple(-Iq(t)/d for t,d in zip(ts,ds)),x)
    else:
        e1,e2,e3=(sum(prod(v) for v in combinations(ts,k)) for k in (1,2,3))
        J=L6-e1*L5+e2*L4-e3
    assert all(d*J(t)==-Iq(t) for t,d in zip(ts,ds))
    for s in rest:
        g=G(s)
        assert g!=K(0) and J(s)!=K(0)
        D=-Iq(s)/J(s)
        assert D!=K(0)
        T=A.row(K,ts+(s,),
             (s*s/2,s**3/3+D,s**4/4+D*L4(s),s**5/5+D*L5(s),s**6/6+D*L6(s)))
        assert T[-1]==K(0)
        W0,W1,W2=(sum(t**j*d*w for t,d,w in zip(ts,ds,T))-D*f(s) for j,f in enumerate(fs))
        U=W1-x*W0
        v=A.syl(K,J,U,3,1)
        assert v!=K(0)
        yield A.norm(g,deg),A.norm(v,deg)

for p in (202751,202987):
    labels=E.set_prime(p,direct)
    A.p=p
    n=0; fixed=ga=de=1
    RR.init(E,p,(0,1))
    for a,b,c,r in permutations(labels,4):
        svals=tuple(s for s in labels if s not in (a,b,c,r))
        assert len(svals)==2
        for s in svals:
            v=(5*s-a-b-c-r)%p
            assert v
            fixed=fixed*v%p
        for K,R,ts,ds,deg in A.openings(a,b,c,r):
            for g,norm in contacts(K,R,ts,ds,tuple(map(K,svals)),deg):
                n+=deg
                ga=ga*g%p;de=de*norm%p
    assert n==3600 and fixed and ga and de
    print(p,"720 fixed fifth placements; 3600 algebraic opening/fifth contacts;",
          "fixed diagonal, G(s), zero-tap determinant norm products",fixed,ga,de)
