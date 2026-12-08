#!/usr/bin/env python3
"""Exact split-prime contacts for the guarded non-grid generalized shadows."""
import sys
from itertools import combinations, permutations
from math import isqrt

DIRECT = "direct" in sys.argv[1:]
p = 1237
D = [1,-27,225,-825,1485,-1287,429]
assert all(p % d for d in range(2,isqrt(p)+1))

def val(F,x):
    a=0
    for c in reversed(F):
        a=(a*x+c)%p
    return a

R=[x for x in range(p) if val(D,x)==0]
assert len(R)==6 and 0 not in R and 1 not in R and D[-1]%p
assert all(d%p for d in range(1,10))

def multiply(A,B):
    W=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            W[i+j]=(W[i+j]+a*b)%p
    return W

def product_roots(rs):
    F=[429%p]
    for x in rs:
        F=multiply(F,[-x,1])
    return F

assert product_roots(R)==[x%p for x in D]

def J(F,x,j=0):
    if DIRECT:
        return sum(c*pow(x,i+j+1,p)*pow(i+j+1,-1,p)
                   for i,c in enumerate(F))%p
    primitive=[0]*(j+1)+[c*pow(i+j+1,-1,p)%p for i,c in enumerate(F)]
    return val(primitive,x)

def det3(T):
    if DIRECT:
        return sum(((-1)**sum(i[k]>i[l] for k in range(3) for l in range(k+1,3)))
                   *T[0][i[0]]*T[1][i[1]]*T[2][i[2]]
                   for i in permutations(range(3)))%p
    A,B,C=T
    return (A[0]*(B[1]*C[2]-B[2]*C[1])
            -A[1]*(B[0]*C[2]-B[2]*C[0])
            +A[2]*(B[0]*C[1]-B[1]*C[0]))%p

N,M=0,0
u,v=1,1
for a in R:
    for r in R:
        F=product_roots([0]+[z for z in R if z!=r])
        q=J(F,a)
        assert q!=0
        if a==r:
            M+=1; v=v*q%p
        else:
            N+=1; u=u*q%p
assert (N,u,M,v)==(30,263,6,1016)
print(f"Single-divisor unequal/same contacts: {N}/{M}; split {p}; products {u}/{v}.")

N,u=0,1
for a,b in permutations(R,2):
    for r,s in combinations([z for z in R if z!=a],2):
        T=product_roots([0]+[z for z in R if z not in (r,s)])
        q=(J(T,a)*J(T,b,1)-J(T,a,1)*J(T,b))%p
        assert q!=0
        N+=1;u=u*q%p
assert (N,u)==(300,650)
print(f"Double-divisor affine two-contact norms: {N}; split {p}; product {u}.")

N,u=0,1
for a in R:
    F=product_roots([0]+[z for z in R if z!=a])
    for rr in combinations([z for z in R if z!=a],3):
        M=[]
        for r in rr:
            dp=val([i*c%p for i,c in enumerate(D) if i],r)
            H8=(-2*r*r*(1-r)*dp)%p
            jr=J(F,r)
            assert jr !=0 and H8 !=0
            M.append([jr,r*jr%p,H8])
        q=det3(M)
        assert q!=0
        N+=1;u=u*q%p
assert (N,u)==(60,209)
print(f"Degenerate first-clean affine-fit triples: {N}; split {p}; product {u}.")
