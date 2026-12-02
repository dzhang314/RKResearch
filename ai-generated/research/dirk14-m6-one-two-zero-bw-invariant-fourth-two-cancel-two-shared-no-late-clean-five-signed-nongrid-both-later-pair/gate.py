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
name,digest=next(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:] if "-solitary-gap-exclusion\t" in row)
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

def leading(K,ts,ys):
    if not direct:return sum(y/prod(t-u for u in ts if u!=t) for t,y in zip(ts,ys))
    A0=[[t**k for k in range(4)]+[y] for t,y in zip(ts,ys)]
    for j in range(4):
        i=next(i for i in range(j,4) if A0[i][j]!=K(0))
        A0[i],A0[j]=A0[j],A0[i]
        v=A0[j][j].inverse()
        A0[j]=[v*x for x in A0[j]]
        for i in range(4):
            if i==j:continue
            v=A0[i][j]
            A0[i]=[x-v*y for x,y in zip(A0[i],A0[j])]
    assert all(A0[i][j]==K(i==j) for i in range(4) for j in range(4))
    return A0[-1][-1]

def pairs(K,R,ts,ds,deg):
    x,G,(H,K1,K2),(L4,L5,L6)=M.measured(K,R,ts,ds)
    g=A.row(K,ts,(K(0),K(1),L4,L5))
    G2=K2-x*K1-sum(t*(t-x)*d*q for t,d,q in zip(ts,ds,g))
    q5=x*prod(x-t for t in ts)
    Iq=R([K(0)]+[q5[k]/K(k+1) for k in range(q5.degree()+1)])
    if direct:
        J=A.interp(ts,tuple(-Iq(t)/d for t,d in zip(ts,ds)),x)
    else:
        e1,e2,e3=(sum(prod(v) for v in combinations(ts,k)) for k in (1,2,3))
        J=L6-e1*L5+e2*L4-e3
    assert all(d*J(t)==-Iq(t) for t,d in zip(ts,ds))
    S1=leading(K,ts,tuple(d/t for t,d in zip(ts,ds)))
    S2=leading(K,ts,ds)
    C1,C2=G-S1*J,G2-S2*J
    return C1,C2,S1,x

for p in (1237,202751,202987):
    labels=E.set_prime(p,direct)
    A.p=p;RR.init(E,p,(0,1))
    n=ns=0;norm=1
    for a,b,c,r in permutations(labels,4):
        m,u,v=M.opening_complement(a,b,c,r)
        for i,w in enumerate((u,v),1):
            for K,R,ts,ds,deg in M.openings(a,b,c,r,(-w,1)):
                assert deg==1 and ds==tuple((ts[0]**(3-i)/6)*t**i for t in ts)
                C1,C2,S1,x=pairs(K,R,ts,ds,deg)
                assert S1==K(0) and C1==(-x*x)*(K(1)/K(6*i))
                ns+=1
        for K,R,ts,ds,deg in M.openings(a,b,c,r,m):
            C1,C2,S1,x=pairs(K,R,ts,ds,deg)
            assert C1.degree()==C2.degree()==3
            d=A.syl(K,C1,C2,3,3)
            assert d!=K(0)
            norm=norm*A.norm(d,deg)%p
            n+=deg
    assert n==1080 and ns==720 and norm
    print(p,"360 ordered quartets;",ns,"literal family roots;",n,
          "other algebraic opening roots; paired signed determinant norm",norm)
