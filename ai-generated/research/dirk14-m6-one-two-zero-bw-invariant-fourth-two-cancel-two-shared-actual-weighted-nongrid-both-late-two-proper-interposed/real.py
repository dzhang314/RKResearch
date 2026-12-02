#!/usr/bin/env python3
"""Directed real-clock checks; no unknown parameter is reduced mod a prime."""
from ast import Assign, Module, Name, parse
from hashlib import sha256
from itertools import combinations, permutations
from os import environ, pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([], ["direct"])
direct = bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-raw15-fifth-closure'))
src=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
T=parse(src.read_text(),filename=str(src))
pos=next(i for i,n in enumerate(T.body) if isinstance(n,Assign) and
         any(isinstance(q,Name) and q.id=='roots' for q in n.targets))
A=ModuleType('fixed_real_clock_boxes'); A.__file__=str(src)
exec(compile(Module(body=T.body[:pos+1],type_ignores=T.type_ignores),str(src),'exec'),A.__dict__)
get=A.Box.get
assert len(A.roots)==6 and all(0<r.lo and r.hi<A.M for r in A.roots)
assert all((r-t).sign()==1 for t,r in combinations(A.roots,2))

cnt=neg=pairs=0
for a0,b0 in permutations(A.roots,2):
    d=5*(5*a0*a0-14*a0*b0+5*b0*b0) if direct else 25*(a0+b0)**2-120*a0*b0
    assert d.sign()
    if d.sign()==-1: neg+=1; continue
    pairs+=1
    for sign in (-1,1):
        z=(5*(a0+b0)+sign*d.sqrt())/6
        assert z.sign()==1
        a,b=a0/z,b0/z
        assert all(q.sign() for q in (a,b,a-1,b-1,a-b,2*a-1,5*a-2,5*a-3))
        for P,Q,R in ((get(1),a,b),(a,get(1),b),(a,b,get(1))):
            W=(P+Q)*(P*Q+R*(P+Q))-6*P*Q*R if direct else Q*Q*(P+R)+P*P*(Q+R)-4*P*Q*R
            assert all(q.sign() for q in (Q-2*P,2*Q-P,W))
        if direct:
            v=A.at((36,-129,-140,1055,-1125,-250,625),a)*a**2
            w=A.at((60,-730,2976,-4680,380,6600,-6000,1250),a)*a
            u=A.at((24,-456,3464,-13560,29850,-37600,26100,-9000,1250),a)
            assert (w*w-4*u*v).sign()==-1
        else:
            F=(5*a*a-5*a+1)
            G=A.at((-1,51,-294,605,-420,-75,125),a)
            assert (F*G).sign()==1
        cnt+=1
assert (neg,pairs,cnt)==(14,16,32)
print('Ordered pairs (negative,positive) and real placements:', neg,pairs,cnt)
print('96 chronological half/double and undivided comparator guards verified.')
print('Each real interposed exterior requires a quadratic with strictly negative discriminant.')

