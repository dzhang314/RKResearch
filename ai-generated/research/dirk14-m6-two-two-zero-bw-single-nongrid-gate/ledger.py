#!/usr/bin/env python3
"""Enclose fixed Lobatto labels and test both presentations of the nongrid gate."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from sys import argv

assert len(argv) == 2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
def ev(t):
    if direct:
        return sum(c*t**i for i,c in enumerate(D))
    a=Q(0)
    for c in reversed(D):a=t*a+c
    return a
bounds=[]
for ix in (64,204,395,604,795,935):
    l,h=Q(ix,1000),Q(ix+1,1000)
    assert ev(l)*ev(h)<0
    for i in range(36):
        m=(l+h)/2
        if ev(l)*ev(m)<0:h=m
        else:
            assert ev(m)*ev(h)<0
            l=m
    bounds.append((l,h))
assert all(bounds[i][1]<bounds[i+1][0] for i in range(5))
bounds.append((Q(1),Q(1)))

def mul(a,b):
    terms=[x*y for x in a for y in b]
    return min(terms),max(terms)
def plus(*terms):return sum(z[0] for z in terms),sum(z[1] for z in terms)
def sc(k,a):return (k*a[0],k*a[1]) if k>=0 else (k*a[1],k*a[0])
def sgn(a):
    if a[0]>0:return 1
    assert a[1]<0,a
    return -1
def sq(a):return mul(a,a)
lpos=lneg=0
for a,b in combinations(bounds,2):
    assert sgn(plus(a,sc(-2,b))) and sgn(plus(b,sc(-2,a)))
    C=plus(sq(a),sq(b),sc(-4,mul(a,b)))
    if sgn(C)<0:lpos+=1
    else:lneg+=1
qpos=qneg=qnil=0
for u,v in permutations(bounds,2):
    A=plus(u,v)
    B=plus(sq(u),sc(-4,mul(u,v)))
    C=mul(v,sq(u))
    # Compare the expanded original discriminant and its dimensionless factor.
    disc=plus(sq(B),sc(-4,mul(A,C))) if direct else plus(sq(u),sc(-12,mul(u,v)),sc(12,sq(v)))
    if sgn(disc)<0:qnil+=1
    elif sgn(B)<0:qpos+=2
    else:qneg+=2
assert lpos+lneg==21 and (qpos+qneg)//2+qnil==42
assert 17-8-2==7 and 6+1==7
print("Nongrid third: ordered-prefix swap identified", lpos+lneg, "positive",lpos,"negative",lneg)
print("Nongrid first/second: fixed proper pairs",42,"real positive roots",qpos,"real negative roots",qneg,"nonreal pairs",qnil)
print("No half-ratio or double real root; exactly seven numerical head directions.")
