#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod
from sys import argv

def mul(f,g):
    a=[Q(0)]*(len(f)+len(g)-1)
    for i,b in enumerate(f):
        for j,c in enumerate(g):a[i+j]+=b*c
    return a

def hull(roots):
    f=[Q(1)]
    for r in roots:f=mul(f,[-r,Q(1)])
    return f

def at(p,x):return sum(c*x**i for i,c in enumerate(p))

def deriv(p):return [i*c for i,c in enumerate(p) if i]

def weight(r,sites):
    if argv[1:]==["direct"]:
        return 1/at(deriv(hull(sites)),r)
    return 1/prod(r-s for s in sites if r!=s)

# Synthetic rational supports exercise the residue identities, including
# a shared headed root of J, with origin-exception or proper-exception.
for exceptional in (Q(0),Q(3)):
    formal=[Q(0),Q(2),Q(3),Q(5),Q(1)]
    roots=[Q(0),Q(2),Q(4),Q(5),Q(6),Q(7),Q(3)]
    J=[r for r in formal if r not in (exceptional,1)]
    assert len(J)==3 and all(r in roots for r in J)
    head=[Q(1),J[-1]]+list(map(Q,range(9,18)))
    assert len(head)==len(set(head))==11 and exceptional not in head
    FS=[r for r in roots if r not in J]
    assert len(FS)==4 and exceptional in FS and not set(head)&set(FS)
    assert 2+5+len(head)==18 and 18-4-13==1
    q={r:weight(r,head+[exceptional]) for r in head+[exceptional]}
    qw={r:-prod(r-s for s in FS if s!=exceptional)*weight(r,head) for r in head}
    delta={r:weight(r,head+FS) for r in head+FS}
    assert len(q)==12 and len(qw)==11 and len(delta)==15
    assert all(q.values()) and all(qw.values()) and all(delta.values())
    for bound,values in ((11,q),(7,qw),(14,delta)):
        assert all(sum(r**j*v for r,v in values.items())==0 for j in range(bound))
    for t in delta:
        assert at(hull(FS),t)*q.get(t,0)+qw.get(t,0)==0
        assert at(hull(FS),t)*delta[t]-(t-exceptional)*q.get(t,0)==0
        assert at(hull(roots),t)*q.get(t,0)+at(hull(J),t)*qw.get(t,0)==0
        for r in J:
            P=at(hull([s for s in roots if s!=r]),t)/at(deriv(hull(roots)),r)
            Rp=at(hull([s for s in J if s!=r]),t)/at(deriv(hull(roots)),r)
            assert P*q.get(t,0)+Rp*qw.get(t,0)==0
            assert P*delta[t]-Rp*(t-exceptional)*q.get(t,0)==0
print("eleven heads and one headless defect; three grade-six cardinal slots in both origin/proper placements")
print("degrees 3/4/11; twelve q and fifteen ordinary-difference pools; all 11/7/14 moments and paid shared-root cancellations")
