#!/usr/bin/env python3
"""Fixed D factors with one selected root repeated in the primitive."""
from itertools import combinations
from math import prod

p=113
roots=[7,21,57,93,107]
D=[-1,20,-120,300,-330,132]
assert 132%p and len(set(roots))==5 and set(roots).isdisjoint({0,1})
assert all(sum(a*x**j for j,a in enumerate(D))%p==0 for x in roots)

def linear(f,x):
    return [-x*f[0]]+[f[i-1]-x*f[i] for i in range(1,len(f))]+[f[-1]]

def primitive(f,u):
    return sum(c*pow(u,j+2,p)*pow(j+2,-1,p) for j,c in enumerate(f))%p

for d,expected in ((2,(80,94)),(3,(90,101))):
    v=[]
    for s in combinations(roots,d):
        f=[1]
        for x in s: f=linear(f,x)
        for a in s:
            v.extend(primitive(linear(f,a),u) for u in roots+[1] if u not in s)
    assert (len(v),prod(v)%p)==expected
print("PASS: 80 and 90 omitted primitives with one selected D-root repeated")
