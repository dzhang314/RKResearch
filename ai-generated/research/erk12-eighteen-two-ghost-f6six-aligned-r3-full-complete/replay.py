#!/usr/bin/env python3
"""Exact split-prime audit of the off-two-node integral column condition."""
from itertools import combinations
from math import prod

p=181
xs=(52,81,91,101,130)
D=(-1,20,-120,300,-330,132)
assert len(set(xs))==5 and p>6 and 132%p
assert all(x not in (0,1) and sum(coef*x**j for j,coef in enumerate(D))%p==0 for x in xs)

def mul_linear(A,a):
    B=[0]*(len(A)+1)
    for i,v in enumerate(A):
        B[i]=(B[i]-a*v)%p
        B[i+1]=(B[i+1]+v)%p
    return B

def column(a,x):
    A=[1]
    for z in xs:
        if z!=a: A=mul_linear(A,z)
    den=a*prod(a-z for z in xs if z!=a)
    assert den%p
    return (sum(v*pow(x,j+2,p)*pow(j+2,-1,p) for j,v in enumerate(A))*pow(den,-1,p))%p

M={(x,a):column(a,x) for a in xs for x in xs}
assert all(M.values())
test=[]
for a,b in combinations(xs,2):
    rem=[x for x in xs if x not in (a,b)]
    residues=[(M[x,a]*M[y,b]-M[x,b]*M[y,a])%p for x,y in combinations(rem,2)]
    assert any(residues)
    test.append(next(t for t in residues if t))
print("five-node split, all 25 integral entries nonzero")
print(f"off-two-node column minors: {len(test)} guarded pairs, witness product {prod(test)%p} mod {p}")
