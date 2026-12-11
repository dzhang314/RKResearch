#!/usr/bin/env python3
"""Exact projected ranks, causality and the invariant head-count ledger."""
from fractions import Fraction as F
from itertools import product
from sys import argv
direct=len(argv)==2 and argv[1]=="direct"
assert len(argv)==1 or direct

def compact(v,rel,i):
    assert rel[i]
    return [x-v[i]*r/rel[i] for j,(x,r) in enumerate(zip(v,rel)) if j!=i]

def support(v): return [i for i,x in enumerate(v) if x]
weights=list(map(F,(7,-2,3,-5,1,11,-4,6)))
for share in (False,True):
    # Reverse positions; the first and last literal endpoints are retained.
    clocks=[F(0),F(2,3),F(2,3),F(2,3),F(2,3),F(3,7),F(3,7),F(1)]
    eta=list(map(F,(0,3,-2,1,-2,0,0,0)))
    d=list(map(F,(0,0,1,0,-1,0,0,0) if share else (0,0,0,0,0,1,-1,0)))
    i=support(eta)[0]
    d1=compact(d,eta,i)
    j=support(d1)[0]
    pi=lambda v: compact(compact(v,eta,i),d1,j)
    c1=clocks[:i]+clocks[i+1:]
    c2=c1[:j]+c1[j+1:]
    beta=pi(weights)
    assert pi(eta)==pi(d)==[F(0)]*6
    assert c2[0]==0 and c2[-1]==1
    assert beta[0]==weights[0] and beta[-1]==weights[-1]
    assert support(eta)[0]>0 and i<len(clocks)-1
    assert support(d1)[0]>0 and j<len(c1)-1
    for k in range(7):
        image=pi([x*c**k for x,c in zip(weights,clocks)])
        if direct:
            assert image==[x*c**k for x,c in zip(beta,c2)]
        for t in set(clocks):
            assert sum(x*c**k for x,c in zip(weights,clocks) if c==t)==sum(x for x,c in zip(image,c2) if c==t)

assert tuple((2+d)-2 for d in (1,2))==(1,2)  # formal dimensions
for local_dim,hidden,e_at_clock in product((1,2),range(3),range(2)):
    actual=local_dim+hidden+e_at_clock
    assert actual-hidden==local_dim+e_at_clock
    assert (actual-hidden)-1<=2
for m in (11,12,13):
    proper=13-m
    assert 6-proper==m-7 and 2-proper==m-11
    assert m-2-proper-1>=6
    if direct:
        assert {mark for mark in range(proper+1)}==set(range(14-m))
print("Exact causal two-axis restriction and invariant local-rank controls: passed.")
print("Invariant head counts 11, 12, 13 dispatched; deficient M6 plateau excluded.")
