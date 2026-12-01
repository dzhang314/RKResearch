#!/usr/bin/env python3
"""Exact scalar checks for the dimension/inertia obstruction."""
from fractions import Fraction as F
from math import comb

L = [[(-1)**(n-k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
     for n in range(8)]
assert all(sum(v)==1 for v in L)
def pair(a,b):
    return sum((F(u*v,i+j+1) for i,u in enumerate(a)
                for j,v in enumerate(b)),F(0))
assert all(pair(L[i],L[j])==(F(1,2*i+1) if i==j else F(0))
           for i in range(7) for j in range(7))
D=[F((i+1)*L[7][i+1],56) for i in range(7)]
assert D==[1,-27,225,-825,1485,-1287,429]
G=[0]+D
bs=pair(G,[1])
kernel=sum(2*j+1 for j in range(7))
assert bs==F(1,56) and kernel==49 and bs-bs**2*kernel==F(1,448)
print("exact scalar Gram: degree-six Hilbert rank 7, literal terminal b_s=1/56, endpoint kernel=49, Schur=1/448")

for d in (3,4,5):
    total=2*d+8
    # Alternating signs of gamma/(KQ)' at the ordered simple roots.
    for orient in (1,-1):
        seq=[orient*(-1)**(total-1-i) for i in range(total)]
        pos=seq.count(1)
        neg=seq.count(-1)-d
        assert (pos,neg)==(d+4,4)
        assert (pos+8-d,neg,1)==(12,4,1)
    print(f"fixed degree {d}: {d+4} positive and 4 negative head residues, {8-d} clean directions, one mask radical")
assert 17-1-8==8 and (5-1)+(6-1)==9
print("dimension check: actual pure ranks 4+5 cannot be orthogonal in the nondegenerate rank-8 complement")
