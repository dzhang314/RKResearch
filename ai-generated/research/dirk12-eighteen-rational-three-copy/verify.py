#!/usr/bin/env python3
"""Independent integer rooted replay of the rational 18-row DIRK12 candidate."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from math import factorial,prod,gcd,lcm
import json,sys
def jshape(J,n,A,b,c):return J['stages']==n and J['order']==12 and len(b)==len(c)==n and all(len(r)==n for r in A)

J=json.loads(Path(sys.argv[1]).read_text())
D=J['common_denominator']
A=[[Q(v) for v in row] for row in J['A']]
b=list(map(Q,J['b']))
c=list(map(Q,J['c']))
n=len(A); assert n==18 and D>0 and jshape(J,n,A,b,c)
assert D==lcm(*(q.denominator for q in (*b,*(x for row in A for x in row))))
assert (A[0][0],A[1][1])==(0,Q(1,60))
assert D==2**14*3**10*5**11*7**10*11**2*13*17*19*29*43*101*409
def sc(q):
    x=q*D;assert x.denominator==1
    return x.numerator
M=[[(j,sc(q)) for j,q in enumerate(row) if q] for row in A]
B=list(map(sc,b))
assert all(not any(row[i+1:]) for i,row in enumerate(A))
assert [sum(row) for row in A]==c
@cache
def masks(n):
    if n==0:return ((),)
    out=[]
    for j in range(1,n+1):
        for u in trees(j):
            for w in masks(n-j):
                if not w or (size(u),u)<=(size(w[0]),w[0]):
                    out.append((u,*w))
    return tuple(out)
@cache
def trees(n):return masks(n-1)
@cache
def size(t):return 1+sum(size(a) for a in t)
@cache
def dens(t):return size(t)*prod(dens(a) for a in t)
@cache
def tap(t):
    u=Phi(t)
    return tuple(sum(a*u[k] for k,a in r) for r in M)
@cache
def Phi(t):
    return tuple(prod(child[j] for child in map(tap,t)) for j in range(n))

for k,l in enumerate((1,1,2,4,9,20,48,115,286,719,1842,4766),1):
    T=trees(k)
    assert len(T)==l
    for t in T:
        assert dens(t)*sum(a*x for a,x in zip(B,Phi(t),strict=True))==D**k,(k,t)
    print(k,l,flush=True)
print('all',sum(len(trees(k)) for k in range(1,13)),'exact rooted conditions through order twelve passed')

bush=((),)*12
tall=()
for _ in range(12):tall=(tall,)
mixed=((),(),((),)*9)
def err(t):
    assert size(t)==13
    return Q(dens(t)*sum(a*x for a,x in zip(B,Phi(t),strict=True))-D**13,D**13)
v=tuple(map(err,(bush,tall,mixed)))
assert v==tuple(Q(J['scaled_next_'+p]) for p in ('bush','tall','mixed'))
assert v==(Q(67,246343680),Q(-27817442027,43016085504000),Q(-1003,1034643456))
assert gcd(v[0].numerator,v[1].numerator)==1 and J['next_num_gcd']==1
assert all(D**13%p.denominator==0 for p in v)
print('common denominator:',D)
print('next bush, tall, mixed:',*v)
print('gcd of bush and tall numerators:',gcd(v[0].numerator,v[1].numerator))

assert -494*v[0].numerator-33*v[2].numerator==1
print('mixed/bush numerator Bezout coefficients: -494 -33')
