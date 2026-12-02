#!/usr/bin/env python3
"""All true fixed reverse debut primitive numerators through the fifth label."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, prod
from sys import argv

assert argv[1:] in ([],['direct'])
direct=argv[1:]==['direct']
D=(1,-27,225,-825,1485,-1287,429)
def ev(f,t,p):
    if direct:
        return sum(c*pow(t,i,p) for i,c in enumerate(f))%p
    y=0
    for c in reversed(f):
        y=(y*t+c)%p
    return y
def hull(R,p):
    if direct:
        return [(-1)**(len(R)-i)*sum(prod(t) for t in combinations(R,len(R)-i))
                for i in range(len(R)+1)]
    f=[1]
    for t in R:
        f=[((f[i-1] if i else 0)-(f[i]*t if i<len(f) else 0))%p
           for i in range(len(f)+1)]
    return f

for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    a=tuple(t for t in range(p) if ev(D,t,p)==0)
    assert len(a)==6 and 0 not in a and 1 not in a and set(a)=={(1-t)%p for t in a}
    assert tuple(429*x%p for x in hull(a,p))==tuple(x%p for x in D)
    X=a+(1,)
    for n in range(1,6):
        out=[]
        for z in X:
            for rr in combinations(tuple(t for t in X if t!=z),n-1):
                f=hull((0,z)+rr,p)
                assert len(f)==n+2 and f[-1]==1
                if direct:
                    q=sum(Q(c*z**(j+1),j+1) for j,c in enumerate(f))
                    assert q.denominator%p
                    q=q.numerator*pow(q.denominator,-1,p)%p
                else:
                    q=sum(c*pow(z,j+1,p)*pow(j+1,-1,p) for j,c in enumerate(f))%p
                assert q
                out.append(q)
        assert len(out)==7*comb(6,n-1)
        print(p,n,len(out),prod(out)%p)
