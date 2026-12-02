#!/usr/bin/env python3
"""Directed exact real count of the roots of each paid cubic."""
from ast import Assign, Module, Name, parse
from hashlib import sha256
from itertools import combinations
from math import prod
from os import environ, pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-raw15-fifth-closure'))
src=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
T=parse(src.read_text(),filename=str(src))
pos=next(i for i,n in enumerate(T.body) if isinstance(n,Assign) and
         any(isinstance(q,Name) and q.id=='roots' for q in n.targets))
A=ModuleType('roots_exact'); A.__file__=str(src)
exec(compile(Module(body=T.body[:pos+1],type_ignores=T.type_ignores),str(src),'exec'),A.__dict__)
assert len(A.roots)==6 and all(0<r.lo and r.hi<A.M for r in A.roots)
assert all((r-q).sign()==1 for q,r in combinations(A.roots,2))

def coefficients(a,b,c):
    ss=(a,b,c)
    f=[0,1]
    for r in ss:f=A.mul(f,[-r,1])
    def I(t,k):return A.at([0]*(k+1)+[v/(j+k+1) for j,v in enumerate(f)],t)
    if not direct:
        def vals(k):
            return tuple([I(t,k+1),-I(t,k)] for t in ss)
        J,K=vals(0),vals(1)
        terms=([J[0],J[1],K[2]],[J[0],K[1],J[2]],[K[0],J[1],J[2]])
        return tuple(sum(s*T[i] for s,T in zip((b-a,a-c,c-b),(A.mm(*ts) for ts in terms)))
                     for i in range(4))
    def C(z):
        I0,I1,I2=(I(a,1)-z*I(a,0),I(b,1)-z*I(b,0),I(c,1)-z*I(c,0))
        J0,J1,J2=(I(a,2)-z*I(a,1),I(b,2)-z*I(b,1),I(c,2)-z*I(c,1))
        return I0*(b*I1*J2-c*I2*J1)-a*I0*(I1*J2-I2*J1)+J0*(c-b)*I1*I2
    s0,s1,sm,s2=(C(z) for z in (0,1,-1,2))
    v2=(s1+sm)/2-s0
    v1v3=(s1-sm)/2
    v3=(s2-s0-2*v1v3-4*v2)/6
    return s0,v1v3-v3,v2,v3

one=three=0
for a,b,c in combinations(A.roots,3):
    d,u,v,w=(10**20*t for t in coefficients(a,b,c))
    assert w.sign()
    if direct:
        # Discriminant sign matches the depressed cubic after a positive scale w^4.
        P=3*w*u-v*v
        Q=27*w*w*d-9*w*v*u+2*v**3
        disc=-4*P**3-Q*Q
    else:
        disc=18*w*v*u*d-4*v**3*d+v*v*u*u-4*w*u**3-27*w*w*d*d
    assert disc.sign()
    if disc.sign()<0:one+=1
    else:three+=1
assert (one,three)==(3,17)
print('20 unordered fixed-clock triples: 3 cubics with one real root and 17 with three; 54 simple real candidates.')

