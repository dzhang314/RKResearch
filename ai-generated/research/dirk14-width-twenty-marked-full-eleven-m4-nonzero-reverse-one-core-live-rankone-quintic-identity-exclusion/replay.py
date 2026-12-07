#!/usr/bin/env python3
from fractions import Fraction
from itertools import combinations
from math import comb,isqrt
D0=[Fraction(k*(-1)**(7-k)*comb(7,k)*comb(7+k,k),56) for k in range(1,8)]
assert D0==[1,-27,225,-825,1485,-1287,429]
for p,expected,product0 in [
    (202751,[8122,39185,86172,116580,163567,194630],77427),
    (202987,[9318,19286,22445,180543,183702,193670],163587),
]:
    assert all(p%d for d in range(2,isqrt(p)+1))
    D=[int(x)%p for x in D0]
    assert D[-1]!=0
    def ev(P,t):
        s=0
        for v in reversed(P):
            s=(s*t+v)%p
        return s
    roots=[t for t in range(p) if ev(D,t)==0]
    assert roots==expected
    assert all(ev([i*D[i]%p for i in range(1,7)],t)!=0 for t in roots)
    count=0
    product=1
    for r in combinations(roots,4):
        P=[0,1]
        for x in r:
            c=[0]*(len(P)+1)
            for i,y in enumerate(P):
                c[i]=(c[i]-x*y)%p
                c[i+1]=(c[i+1]+y)%p
            P=c
        for a in roots:
            if a in r:
                continue
            value=sum(c*pow(a,i+2,p)*pow(i+2,-1,p)
                      for i,c in enumerate(P))%p
            assert value
            product=product*value%p
            count+=1
    assert (count,product)==(30,product0)
    print(f"{p}: 30 fixed zero-root quintic primitive values; product {product}.")
