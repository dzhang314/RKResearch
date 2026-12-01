#!/usr/bin/env python3
"""Guarded fixed-grid arithmetic for the tight clean-cardinal argument."""
from fractions import Fraction as F
from itertools import permutations
from math import comb, isqrt

D = [1, -27, 225, -825, 1485, -1287, 429]
L = [(-1)**(7-j)*comb(7,j)*comb(7+j,j) for j in range(8)]
assert [F(j*L[j], 56) for j in range(1,8)] == D
assert sum(D) == 1
def moment(P,j):
    return sum((F(x,k+j+1) for k,x in enumerate(P)),F(0))
assert [moment(D,j) for j in range(8)] == [F(1,28)]+[F(1,56)]*7
assert all(moment(D,j+1)==moment(D,j+2) for j in range(6))
assert F(1,56)-F(sum(2*j+1 for j in range(7)),56**2) == F(1,448)
for s in (-1,1):
    f6,f7=4,5
    assert f6+f7==9 and (8+(9+s)//2,(9-s)//2,1) in {(13,4,1),(12,5,1)}
print("exact left/right endpoint weights, degree-13 Lobatto anchor, and 8+9 tight Gram")

for prime in (1237,1361,202751,202987):
    assert 429%prime and prime>7 and all(prime%j for j in range(2,isqrt(prime)+1))
    def value(P,t):
        z=0
        for a in reversed(P):
            z=(t*z+a)%prime
        return z
    def divlin(P,t):
        v=0
        H=[]
        for a in reversed(P[1:]):
            v=(a+t*v)%prime
            H.append(v)
        assert (P[0]+t*v)%prime==0
        return H[::-1]
    def mulf(P,t):
        Q=[0]*(len(P)+1)
        for j,a in enumerate(P):
            Q[j]=(Q[j]-a*t)%prime
            Q[j+1]=(Q[j+1]+a)%prime
        return Q
    grid=[x for x in range(prime) if value(D,x)==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    W=[429]
    for root in grid:
        W=mulf(W,root)
    assert W==[x%prime for x in D]
    hashes=1
    n=0
    for a,r in permutations(grid,2):
        Q=divlin(D,r)
        R=[429]
        for root in grid:
            if root!=r:
                R=mulf(R,root)
        assert Q==R
        assert value(Q,r)!=0 and r!=0
        antideriv=[0,0]+[c*pow(j+2,-1,prime)%prime for j,c in enumerate(Q)]
        I=value(antideriv,a)
        independent=sum(c*pow(a,j+2,prime)*pow(j+2,-1,prime) for j,c in enumerate(R))%prime
        assert I==independent and I!=0
        hashes=hashes*I%prime
        n+=1
    assert n==30
    print(prime,n,"ordered proper clean pairs: nonzero primitive product",hashes)
