#!/usr/bin/env python3
"""Exact coefficients for the distinct charged-zero seventh argument."""
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def add(a,b):
    c=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a): c[i]+=x
    for i,x in enumerate(b): c[i]+=x
    return c
def ev(a,x):
    z=Q(0)
    for p in reversed(a): z=z*x+p
    return z
for k,v,A,B,d in [(Q(2),Q(-3),Q(7,8),Q(5),Q(4)),
                   (Q(1,4),Q(2),Q(0),Q(-3),Q(2)),
                   (Q(-3),Q(-1),Q(14),Q(-2,3),Q(0))]:
    data=lambda u:(u-k)*((1-u)*(u-A)+d*(u-k*(1-u))/(k*v))+B*k*v*(1-u)
    if direct:
        # One-sided Newton finite differences at 0,1,2,3.
        p=list(map(data,map(Q,range(4))));out=[Q(0)]*4
        h=[Q(1)]
        for i in range(4):
            out=add(out,[p[0]*c for c in h])
            h=[m/(i+1) for m in mul(h,[-i,1])]
            p=[p[j+1]-p[j] for j in range(len(p)-1)]
    else:
        out=add(mul([-k,1],add(mul([1,-1],[-A,1]),
                       [-d/v,d*(1+k)/(k*v)])),[B*k*v,-B*k*v])
    assert out[3]==-1
    for x in range(3,8):
        u=Q(1,x)
        mprev=Q(7);mold=-(u/(1-u)-k)*mprev/(k*v)
        assert ev(out,u)==data(u)
        if u!=k:
            mn=-k*v*mprev/(u-k)
            lhs=(u-A)*mprev-d*mold-B*mn
            assert lhs*(u-k)*(1-u)==ev(out,u)*mprev
print("Three exact cubic coefficient fixtures; five adjacent-index tests each, including U=k without dividing there.")
for v in map(Q,(1,-1,4,-17)):
    if direct:
        m={4:Q(1)}
        for x in (5,6): m[x]=v*x*m[x-1]/(x-4)
        d4=(Q(1,6)-Q(1,5))*m[5]/m[4]
        d5=(Q(1,7)-Q(1,5))*m[6]/m[5]
    else: d4,d5=-v/6,-6*v/35
    assert (d4,d5)==(-v/6,-6*v/35) and d4-d5==v/210!=0
print("Live index four: two original diagonal values differ by the nonzero v/210.")

