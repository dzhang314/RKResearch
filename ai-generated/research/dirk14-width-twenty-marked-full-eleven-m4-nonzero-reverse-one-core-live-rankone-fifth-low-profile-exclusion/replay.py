#!/usr/bin/env python3
from fractions import Fraction
from math import comb,isqrt
from itertools import combinations_with_replacement
D0=[Fraction(k*(-1)**(7-k)*comb(7,k)*comb(7+k,k),56) for k in range(1,8)]
assert D0==[1,-27,225,-825,1485,-1287,429]
for p,expected_roots,expected1,expected2 in [
    (202751,[8122,39185,86172,116580,163567,194630],185690,56210),
    (202987,[9318,19286,22445,180543,183702,193670],175261,134016),
]:
    assert all(p%d for d in range(2,isqrt(p)+1))
    D=[int(x)%p for x in D0]
    assert D[-1]!=0
    def ev(a,t):
        s=0
        for v in reversed(a):
            s=(s*t+v)%p
        return s
    roots=[t for t in range(p) if ev(D,t)==0]
    assert roots==expected_roots
    assert all(ev([i*D[i]%p for i in range(1,7)],t)!=0 for t in roots)
    grid=[0]+roots
    def poly(r):
        P=[1]
        for x in r:
            c=[0]*(len(P)+1)
            for i,y in enumerate(P):
                c[i]=(c[i]-x*y)%p
                c[i+1]=(c[i+1]+y)%p
            P=c
        return P
    def J(P,a,m):
        return sum(c*pow(a,i+m+1,p)*pow(i+m+1,-1,p)
                   for i,c in enumerate(P))%p
    product=1
    count=0
    for k in range(5):
        for r in combinations_with_replacement(grid,k):
            if any(r.count(x)>3 for x in set(r)) or k-len(set(r))>2:
                continue
            P=poly(r)
            for a in roots:
                if a in r:
                    continue
                value=J(P,a,1)
                assert value
                product=product*value%p
                count+=1
    assert (count,product)==(1224,expected1)
    print(f"{p}: 1224 fixed primitive values; product {product}.")
    product=1
    count=0
    for k in range(4):
        for r in combinations_with_replacement(grid,k):
            if any(r.count(x)>2 for x in set(r)):
                continue
            P=poly(r)
            for a in roots:
                if a in r:
                    continue
                j1,j2,j3=[J(P,a,m) for m in (1,2,3)]
                value=(j1*j3-j2*j2)%p
                assert value
                product=product*value%p
                count+=1
    assert (count,product)==(468,expected2)
    print(f"{p}: 468 fixed Gram determinants; product {product}.")
