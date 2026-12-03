#!/usr/bin/env python3
"""Exact small checks for the two measured F8 terms and cubic fit."""
from fractions import Fraction as F
from itertools import product
from math import factorial
import sys
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def at(p,x):
    out=F(0)
    for c in reversed(p): out=out*x+c
    return out
def coeff(p,k): return p[k] if k<len(p) else 0
def solve(a,b):
    n=len(b)
    mat=[list(map(F,row))+[F(x)] for row,x in zip(a,b)]
    for j in range(n):
        i=next(i for i in range(j,n) if mat[i][j])
        mat[i],mat[j]=mat[j],mat[i]
        p=mat[j][j]
        mat[j]=[x/p for x in mat[j]]
        for i in range(n):
            if i!=j:
                r=mat[i][j]
                mat[i]=[a-r*b for a,b in zip(mat[i],mat[j])]
    return [a[-1] for a in mat]

n=0
for tc,c0,c1,c2 in product([F(-1,7),F(3,2)],[2,-3],[-4,3],[-5,0,1]):
    u=[F(1),F(-1),F(0),F(0)]
    w=[F(0),F(0),F(2),F(-2)]
    a=[r+s for r,s in zip(u,w)]
    v2=[z*z for z in a]
    e=[F(1),F(1),F(-1),F(-1)]
    assert dot(e,u)==dot(e,w)==sum(e)==0 and dot(e,v2)!=0
    X=[c0*s+c1*t+c2*z+tc*F(7,13) for s,t,z in zip(u,w,v2)]
    Xs=tc/56
    for w0 in ([F(1,2),F(1,2),F(0),F(0)], [F(0),F(0),F(1,2),F(1,2)]):
        if direct:
            chi0,chi1=solve([[F(1,56),0],[0,dot(e,v2)]],[Xs,dot(e,X)])
            value=chi0*F(7,13)+chi1*dot(w0,v2)
        else:
            value=56*F(7,13)*Xs+dot(w0,v2)*dot(e,X)/dot(e,v2)
        assert dot(w0,u)==dot(w0,w)==0 and sum(w0)==1
        assert value==dot(w0,X)
    n+=1
assert n==24
print(f"{n} exact raw four-value controls for independent literal scalar/square detector terms.")

n=0
L=list(map(F,[-1,56,-756,4200,-11550,16632,-12012,3432]))
for m in (11,12,13):
    t=13-m
    nodes=list(map(F,range(-4,m-4)))
    U=F(-3,11); lam=F(13,17)
    scale=[]
    for i,x in enumerate(nodes):
        if direct:
            scale.append(U*F((-1)**(m-1-i),factorial(i)*factorial(m-1-i)))
        else:
            z=F(1)
            for j,y in enumerate(nodes):
                if i!=j: z*=x-y
            scale.append(U/z)
    f=[F(2*i-9) for i in range(7-t)]
    for dg,dr in product(range(3-t),range(4)):
        g=[F(3*i+7) for i in range(dg+1)]
        R=[F(-i-2) for i in range(dr+1)]
        A=mul(mul(f,[F(0),F(0),F(0),F(1)]),R)
        B=mul(mul(L,[F(0),F(0),F(0),F(1)]),g)
        ev=-dot(scale,[at(A,x) for x in nodes])
        omega=ev-lam*dot(scale,[at(B,x) for x in nodes])
        assert ev==-U*f[-1]*coeff(R,3)
        assert omega==-U*(f[-1]*coeff(R,3)+lam*L[-1]*coeff(g,2-t))
        n+=1
assert n==24
print(f"{n} exact cubic reverse/literal terminal leading reads, with all polynomial degree drops.")
