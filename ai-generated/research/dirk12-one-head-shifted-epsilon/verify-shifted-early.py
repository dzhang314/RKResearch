#!/usr/bin/env python3
"""Check shifted moments and directed taps on varied exact late bodies."""
from fractions import Fraction as Q
from functools import reduce
from math import gcd,prod
from itertools import permutations
from pathlib import Path
from runpy import run_path
P=Path(__file__).resolve().parent
E=run_path(str(P/'symmetric-late.py')); poly,ymom,val,paid,eps,choices=map(E.get,('poly','ymom','val','paid','epsnorm','earlylate'))
for z,u,j0,j1 in ((Q(5,6),Q(1,2),Q(29,5040),Q(1,1008)),(Q(5,8),Q(3,8),Q(59,26880),Q(3,8960))):
    p=tuple(poly((Q(0),z,u)))
    assert (ymom(p,3),ymom((Q(0),)+p,3))==(j0,j1) and gcd(j0.numerator,j1.numerator)==1
    print('explicit epsilon-support top cut for copies',z,u,'moments',j0,j1)
C0=tuple(Q(i,12) for i in (1,2,3,6,9,10,11)); c,d=Q(1,12),Q(1,6)
def literal(C,c,d):
    R=poly(x for x in C if x not in (c,d)); f=(Q(0),*R)
    return c*val(R,c)*ymom(f,3)/(6*d*val(R,d)*ymom((Q(0),*poly(x for x in C if x!=c)),1))
assert literal(C0,c,d)==-Q(5825,2184) and literal(C0,d,c)==-Q(466,75)
print('directed varying-body tap',literal(C0,c,d),literal(C0,d,c))
for m,C,co,N,allowed in E['banks'](0):
    row=tuple(x for x in C if x not in co)
    assert all(sum(x**j*y for x,y in N.items())==Q(1,(j+1)*(j+2)) for j in range(1,9))
    assert all(literal(C,x,y)==a for (x,y),a in allowed.items())
    reflected=[(x,y,literal(C,x,y)) for x,y in permutations(row,2) if x+y==1 and N[x] and N[y]]
    assert all(v==x/(6*y) for x,y,v in reflected)
    print('late',' '.join(map(str,C)),'paid directed cut count',len(allowed),'reflection',len(reflected))
