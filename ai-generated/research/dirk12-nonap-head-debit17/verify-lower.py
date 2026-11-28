#!/usr/bin/env python3
"""Independent concrete integer-rooted replay of the folded 19-row lower control."""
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
n=len(A); assert n==19 and D>0 and factorial(12)**40%D==0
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
bad=[]
for k,l in enumerate((1,1,2,4,9,20,48,115,286,719,1842,4766),1):
    T=trees(k)
    assert len(T)==l
    fails=[]
    for t in T:
        read=sum(a*x for a,x in zip(B,Phi(t),strict=True))
        e=dens(t)*read-D**k
        if e:fails.append((t,e))
    print(k,l,len(fails))
    if k<=11:assert not fails
    else:assert fails;bad.extend(fails)
print('all 3047 rooted conditions through eleven pass')
print('order-12 failures:',len(bad),'first:',bad[0][0], 'nonzero rational normalized defect:',Q(bad[0][1],D**12))

g=gcd(*(e for _,e in bad))
while (u:=gcd(g,factorial(12)))>1:g//=u
print("unpaid part of common next-order defect divisor:",g)
