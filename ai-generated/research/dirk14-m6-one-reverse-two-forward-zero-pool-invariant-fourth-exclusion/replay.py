#!/usr/bin/env python3
"""Exact fixed-grid scalar gates for the invariant original M6 prefix."""
from fractions import Fraction
from itertools import combinations, permutations
from math import isqrt,prod

D=(1,-27,225,-825,1485,-1287,429)
def ev(cs,x,p):
    ans=0
    for c in reversed(cs): ans=(ans*x+c)%p
    return ans
def hull(rs):
    h=[1]
    for r in rs:
        new=[0]*(len(h)+1)
        for k,c in enumerate(h):
            new[k]-=r*c
            new[k+1]+=c
        h=new
    return h

def det3(M):
    return sum((-1)**sum(j>k for j,k in combinations(s,2))*prod(M[j][s[j]] for j in range(3))
               for s in permutations(range(3)))

def red(x,p):
    f=Fraction(x)
    return f.numerator*pow(f.denominator,-1,p)%p

def values(R,p):
    Dets,Simple,Repeat=[],[],[]
    def J(f,x,k,mod):
        if mod: return sum(c*pow(x,j+1+k,p)*pow(j+1+k,-1,p) for j,c in enumerate(f))%p
        return sum(Fraction(c*x**(j+1+k),j+1+k) for j,c in enumerate(f))
    for S in combinations(R,3):
        M=hull(S)
        cols=lambda mod:[[J(M,x,1,mod),x*J(M,x,1,mod),J(M,x,2,mod)] for x in S]
        direct=det3(cols(True))%p
        assert direct==red(det3(cols(False)),p) and direct!=0
        Dets.append(direct)
        for t in R:
            if t in S: continue
            first=J(M,t,1,True)
            second=J(hull((*S,t)),t,1,True)
            assert first==red(J(M,t,1,False),p)!=0
            assert second==red(J(hull((*S,t)),t,1,False),p)!=0
            Simple.append(first)
            Repeat.append(second)
    return Dets,Simple,Repeat
for p in (1237,1361,202751,202987):
    assert 429%p and all(p%j for j in range(2,isqrt(p)+1))
    R=tuple(r for r in range(p) if ev(D,r,p)==0)
    assert len(R)==6 and 0 not in R and 1 not in R
    assert [429*x%p for x in hull(R)]==[x%p for x in D]
    rows=values(R,p)
    assert tuple(map(len,rows))==(20,60,60)
    print(f"{p}: 20 third collinearity determinants, 60/60 simple/repeat integrals; products {[prod(x)%p for x in rows]}")
