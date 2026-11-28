#!/usr/bin/env python3
"""Actual scaled nine-row old block at the relevant two-copy choice."""
from pathlib import Path
from fractions import Fraction as Q
from math import lcm
import json
import early5 as E
D=json.loads(Path('compressed9.json').read_text());s=Q(3,4)
c=[s*Q(x) for x in D['c']]; A=[[s*Q(x) for x in r] for r in D['A']]; P=[[Q(x)/s**j for x in r] for j,r in enumerate(D['decoder'])]
assert (c[7],c[8])==(Q(5,8),Q(3,8))
k=lcm(*(x.denominator for r in A for x in r));L=lcm(*(x.denominator for r in P for x in r));assert E.paid(Q(1,k*L))
R0,R=E.rooted_audit(A,c,7);assert R[:6]==[0,0,0,1,2,3]
assert all(not e[i] for e in R0 for i in (0,7,8))
assert all(not e[4] for e in R0[:37])
assert all([E.dot(r,[x**j for x in c]) for r in P]==[int(j==k) for k in range(6)] for j in range(6))
for i in (7,8):
    assert A[i]==[sum(c[i]**(k+1)*line[j]/(k+1) for k,line in enumerate(P)) for j in range(9)]
Q6=[E.dot(U,[x**6 for x in c]) for U in P]
F=[[E.dot(U,e)+Q(7,E.fact(t))*x for U,x in zip(P,Q6,strict=True)]+[-Q(7,E.fact(t))] for t,e in zip(E.all_trees(7),R0[37:],strict=True)]
assert E.rank(F)==4 and all(not sum(a*x**i for i,a in enumerate(f)) for f in F for x in (Q(0),c[7],c[8]))
assert all(all(not E.dot(u,e) for u in P) for e in R0[:37])
print('actual scaled nine-row clocks',c,'copy 5/8,3/8, old/decoder denominator',k,L,'ranks E',R)
print('all 85 exact rooted vectors, monomial left inverse, both full copy rows and rank-four top band verified')
def W(M):return [[str(x) for x in r] for r in M]
Path('compressed9-scaled-three-fourths.json').write_text(json.dumps(dict(c=list(map(str,c)),A=W(A),decoder=W(P),D=k,Dmap=L),separators=(',',':'))+'\n')
