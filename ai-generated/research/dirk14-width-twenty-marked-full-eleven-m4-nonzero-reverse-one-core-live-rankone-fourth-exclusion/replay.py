#!/usr/bin/env python3
from fractions import Fraction
from math import comb,isqrt
from itertools import combinations,combinations_with_replacement
p=1361
assert all(p%d for d in range(2,isqrt(p)+1))
D=[Fraction(k*(-1)**(7-k)*comb(7,k)*comb(7+k,k),56) for k in range(1,8)]
assert D==[1,-27,225,-825,1485,-1287,429]
D=[int(x)%p for x in D]
assert D[-1]!=0
def ev(a,t):
    s=0
    for v in reversed(a):
        s=(s*t+v)%p
    return s
roots=[t for t in range(p) if ev(D,t)==0]
assert roots==[228,425,610,752,937,1134]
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
count=fallback=0
for k in range(5):
    for r in combinations_with_replacement(grid,k):
        if (len(set(r))<k and k>=4) or any(r.count(x)>2 for x in set(r)):
            continue
        P=poly(r)
        for a in roots:
            if a in r:
                continue
            j1,j2=J(P,a,1),J(P,a,2)
            assert j1 or j2
            fallback+=not j1
            product=product*(j1 or j2)%p
            count+=1
assert (count,fallback,product)==(558,1,151)
print("Split prime and all six simple proper roots verified.")
print("558 fixed-fit primitive pairs: no simultaneous zeros; one fallback, product 151 modulo 1361.")
product=1
count=0
for k in range(3):
    for r in combinations(grid,k):
        P=poly(r)
        for a in roots:
            if a in r:
                continue
            j1,j2,j3=[J(P,a,m) for m in (1,2,3)]
            det=(j1*j3-j2*j2)%p
            assert det
            product=product*det%p
            count+=1
assert (count,product)==(132,873)
print("132 degree-two Gram determinants: product 873 modulo 1361.")
