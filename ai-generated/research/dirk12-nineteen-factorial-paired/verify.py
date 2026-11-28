#!/usr/bin/env python3
"""Independent integer rooted replay of the full paid 19-row DIRK12 candidate."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from math import factorial,prod,gcd
import json,sys
J=json.loads(Path(sys.argv[1]).read_text())
D=J['common_denominator']
A=[[Q(v) for v in row] for row in J['A']]
b=list(map(Q,J['b']))
c=list(map(Q,J['c']))
n=len(A); assert n==19 and D>0 and factorial(12)**5%D==0 and factorial(12)**4%D!=0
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
for i in range(12):tall=(tall,)
def err(t):return Q(dens(t)*sum(a*x for a,x in zip(B,Phi(t),strict=True))-D**13,D**13)
a,b=map(err,(bush,tall))
assert a==Q(J['scaled_next_bush']) and b==Q(J['scaled_next_tall'])
h=gcd(a.numerator,b.numerator)
while (g:=gcd(h,factorial(12)))>1:h//=g
assert h==1 and gcd(a.numerator,b.numerator)==1
print('independent exact next bush, tall and common unpaid divisor:',a,b,h)

m13=((),(),((),)*9)
c=err(m13)
assert c==Q(-485825,27935373312)
assert -208128*a.numerator-212801*c.numerator==1
print("mixed 3/10 next defect and integer Bezout:",c,-208128,-212801)
print("minimum factorial exponent:",5)
