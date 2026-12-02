#!/usr/bin/env python3
"""Four complete fixed places; independent direct primitive arithmetic."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
from sys import argv

assert argv[1:] in ([],['direct'])
direct=argv[1:]==['direct']
D=(1,-27,225,-825,1485,-1287,429)

def evalp(f,x,p):
    if direct:
        return sum(c*pow(x,i,p) for i,c in enumerate(f))%p
    ans=0
    for c in reversed(f):
        ans=(ans*x+c)%p
    return ans

def hull(xs,p):
    if direct:
        return tuple((-1)**(len(xs)-i)*sum(prod(C) for C in combinations(xs,len(xs)-i))
                     for i in range(len(xs)+1))
    h=(1,)
    for x in xs:
        h=tuple(((h[i-1] if i else 0)-(x*h[i] if i<len(h) else 0))%p
                for i in range(len(h)+1))
    return h

def gaps(f,a,p):
    if direct:
        j=[sum(Q(c*a**(i+k+1),i+k+1) for i,c in enumerate(f)) for k in range(3)]
        d=j[0]*j[2]-j[1]*j[1]
        assert d.denominator%p and j[0].denominator%p
        return tuple(x.numerator*pow(x.denominator,-1,p)%p for x in (j[0],d))
    j=[sum(c*pow(a,i+k+1,p)*pow(i+k+1,-1,p) for i,c in enumerate(f))%p for k in range(3)]
    return j[0],(j[0]*j[2]-j[1]*j[1])%p

for p in (1237,1361,202751,202987):
    assert all(p%i for i in range(2,isqrt(p)+1)) and p>13 and 429%p
    roots=tuple(a for a in range(p) if evalp(D,a,p)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(429*c%p for c in hull(roots,p))==tuple(c%p for c in D)
    for n in (4,5):
        tests=[]
        for a in roots:
            for rr in combinations((0,)+tuple(x for x in roots if x!=a),n):
                f=hull(rr,p)
                assert evalp(f,a,p) and len(f)==n+1 and f[-1]==1
                test=gaps(f,a,p)
                assert all(test)
                tests.append(test)
        assert len(tests)=={4:90,5:36}[n]
        print(p,n,len(tests),"primitive/determinant products",
              *(prod(col)%p for col in zip(*tests)))
