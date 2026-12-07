#!/usr/bin/env python3
from fractions import Fraction
from math import comb, isqrt

p = 1361
assert all(p % j for j in range(2, isqrt(p) + 1))
D = [Fraction(k * (-1)**(7-k) * comb(7,k) * comb(7+k,k), 56)
     for k in range(1,8)]
assert D == [1,-27,225,-825,1485,-1287,429]
D = [int(v) % p for v in D]
assert D[-1] != 0

def ev(a,t):
    s = 0
    for v in reversed(a):
        s = (s*t + v) % p
    return s

def mul(a,b):
    c = [0] * (len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % p
    return c

roots = [t for t in range(p) if ev(D,t) == 0]
assert roots == [228,425,610,752,937,1134]
assert all(ev([i*D[i] % p for i in range(1,7)],t) != 0
           for t in roots)
assert all(t != 0 and t != 1 and (1-t) % p in roots for t in roots)
product = 1
count = 0
for a in roots:
    for b in roots:
        if a == b:
            continue
        P = [1]
        for t in roots:
            if t not in (a,b):
                P = mul(P,[-t,1])
        value = sum(c*(pow(a,i+3,p)*pow(i+3,-1,p)
                      -a*pow(a,i+2,p)*pow(i+2,-1,p))
                    for i,c in enumerate(P)) % p
        assert value != 0
        product = product * value % p
        count += 1
assert count == 30 and product == 1195
print("Thirty ordered anchored contrast integrals verified; reflection preserves the roles.")
print("Product of monic J[x(x-a)P](a) residues: 1195 modulo 1361.")
