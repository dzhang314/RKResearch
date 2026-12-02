#!/usr/bin/env python3
"""Exact small continuous-adjoint degree controls for the causal order transfer."""
from fractions import Fraction as F
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
def contexts(n):
    yield (),0
    for slot in range(1,n+1):
        for rest,grade in contexts(n-slot):
            yield (slot,)+rest,grade+slot
            if slot==1:yield (0,)+rest,grade+slot

def moment(k,p):
    return sum(v/F(i+k+1) for i,v in enumerate(p))
def comp(cs):
    p=[F(1)]
    for c in reversed(cs):
        if c:
            p=[F(0)]*c+p
        else:
            g=[v/F(j+1) for j,v in enumerate(p)]
            p=[sum(g)]+[-v for v in g]
    return p
def forward(cs,k):
    coeff=F(1)
    for c in cs:
        if c==0:
            k+=1
            coeff/=k
        else:
            k+=c
    return coeff/(k+1)
def dual_moment(cs,k):
    if not cs:return F(1,k+1)
    c=cs[0]
    return dual_moment(cs[1:],k+(c or 1))/(k+1 if not c else 1)

cnt=0; grades=[0]*6
for es,g in contexts(5):
    p=comp(es)
    assert len(p)-1<=g
    assert g==sum(x or 1 for x in es)
    grades[g]+=1
    for k in range(14-g):
        check=dual_moment(es,k) if direct else forward(es,k)
        assert check==moment(k,p)
        cnt+=1
assert grades==[1,2,5,13,34,89]
assert cnt==1384
print(sum(grades),"degree-bounded polynomial adjoints;",cnt,"exact rooted monomial controls")
