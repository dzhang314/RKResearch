#!/usr/bin/env python3
"""Exact Lobatto cardinal residue identity; no numerically located roots."""
from fractions import Fraction as F
from math import comb

D=[1,-27,225,-825,1485,-1287,429]
L7=[(-1)**(7+j)*comb(7,j)*comb(7+j,j) for j in range(8)]
den=840
def mul(f,g):
    p=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):p[i+j]+=a*b
    return p
def rem(f,g):
    f=[F(c) for c in f]
    for j in range(len(f)-len(g),-1,-1):
        c=f[j+len(g)-1]/g[-1]
        for k,b in enumerate(g):f[j+k]-=c*b
    assert not any(f[len(g)-1:])
    return f[:len(g)-1]
H=mul([0,-1,1],D)
assert [k*H[k] for k in range(1,len(H))]==L7
assert [k*L7[k] for k in range(1,len(L7))]==[56*d for d in D]
I=[0]*8
for i in range(8):
    for j in range(i+1,9):
        assert den%(i+1)==0
        I[j-1-i]+=H[j]*(den//(i+1))
assert I==[-15,3516,-63588,399672,-1166550,1727880,-1261260,360360]
K=[0,-243936,8635872,-86120832,377844096,-853776000,1037984640,-645765120,161441280]
lhs=[56*c for c in mul(I,L7)];lhs[0]-=840
assert lhs==mul(D,K) and not any(rem(lhs,D))
print("Exact shifted Legendre derivative, eight-node cardinal integral polynomial, and residue factor identities pass.")
