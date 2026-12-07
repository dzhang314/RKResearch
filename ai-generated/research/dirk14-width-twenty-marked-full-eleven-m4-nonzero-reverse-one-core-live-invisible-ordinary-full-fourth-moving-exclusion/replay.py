#!/usr/bin/env python3
from itertools import combinations
from math import isqrt

def verify(p, roots, expected):
    assert all(p % j for j in range(2, isqrt(p)+1))
    D=[1,-27,225,-825,1485,-1287,429]
    def ev(A,x):
        y=0
        for v in reversed(A):
            y=(y*x+v)%p
        return y
    assert D[-1]%p and len(set(roots))==6
    assert all(ev(D,x)==0 and ev([i*D[i] for i in range(1,7)],x)!=0
               and x not in (0,1) for x in roots)
    def poly(R):
        P=[1]
        for x in R:
            c=[0]*(len(P)+1)
            for i,v in enumerate(P):
                c[i]=(c[i]-x*v)%p
                c[i+1]=(c[i+1]+v)%p
            P=c
        return P
    def J(P,a,k):
        return sum(v*pow(a,i+k+1,p)*pow(i+k+1,-1,p)
                   for i,v in enumerate(P))%p
    product=1
    count=0
    for k in range(4):
        for R in combinations([0]+roots,k):
            P=poly(R)
            for a in roots:
                if a in R:
                    continue
                j1,j2,j3=[J(P,a,i) for i in (1,2,3)]
                d=(j1*j3-j2*j2)%p
                assert d
                product=product*d%p
                count+=1
    assert (count,product)==(252,expected)
    print(f"252 degree-at-most-three Gram roles, product {product} modulo {p}.")
verify(202751,[8122,39185,86172,116580,163567,194630],197422)
verify(202987,[9318,19286,22445,180543,183702,193670],179741)
