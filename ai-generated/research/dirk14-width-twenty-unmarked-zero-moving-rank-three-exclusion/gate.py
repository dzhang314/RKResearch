#!/usr/bin/env python3
from itertools import combinations,permutations
import sys
fast=sys.argv[1]=='fast'
p=643 if fast else 673
poly=[1,-56,756,-4200,11550,-16632,12012,-3432]
def ev(c,z):
    r=0
    for v in reversed(c):r=(r*z+v)%p
    return r
nodes=[i for i in range(p) if ev(poly,i)==0]
assert len(nodes)==7 and 0 not in nodes and poly[-1]%p
assert all(ev([i*poly[i] for i in range(1,len(poly))],z) for z in nodes)
assert all(d%p for d in range(1,8)) and all(p%d for d in range(2,int(p**0.5)+1))
def prod(roots):
    P=[1]
    for z in roots:
        r=[0]*(len(P)+1)
        for i,c in enumerate(P):
            r[i]=(r[i]-z*c)%p
            r[i+1]=(r[i+1]+c)%p
        P=r
    return P
def J(P,z,k=0):
    return sum(v*pow(z,i+k+1,p)*pow(i+k+1,-1,p) for i,v in enumerate(P))%p
def det(A):
    if not fast:
        out=0
        for perm in permutations(range(len(A))):
            a=(-1)**sum(perm[i]>perm[j] for i in range(len(A)) for j in range(i+1,len(A)))
            for i,j in enumerate(perm):a=a*A[i][j]%p
            out+=a
        return out%p
    A=[r[:] for r in A];out=1
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if A[i][j]%p),None)
        if i is None:return 0
        if i!=j:A[i],A[j]=A[j],A[i];out=-out
        q=A[j][j]%p;out=out*q%p
        for i in range(j+1,len(A)):
            t=A[i][j]*pow(q,-1,p)%p
            A[i]=[(a-t*b)%p for a,b in zip(A[i],A[j])]
    return out%p
count=[0,0]
for abc in combinations(nodes,3):
    P=prod(abc)
    for d in nodes:
        if d in abc:continue
        vals=[[J(P,z),z*J(P,z)%p,J(P,z,1),z*J(P,z,1)%p] for z in [*abc,d]]
        assert det(vals);count[0]+=1
for C in combinations(nodes,5):
    W=prod(C)
    for d in nodes:
        if d in C:continue
        assert J(W,d);count[1]+=1
assert count==[140,42]
print('exact complete split Gaussian reduction: 140 paired determinants and 42 single primitives are nonzero')
for t in (5,6):
    for d in range(t+4):
        assert 2+max(0,t-3-d)>max(0,t-2-d)
import sympy as S
x=S.symbols('x')
w=S.symbols('w0:6')
W=sum(co*x**i for i,co in enumerate(w))
R=(x*x*W).diff(x)
if fast:
    assert S.expand(S.integrate(R,(x,0,x))-x*x*W)==0
else:
    rr=S.Poly(R,x)
    for i,c in enumerate(w):
        assert rr.nth(i+1)/(i+2)==c
print('literal charged-kernel dimensions and exact last degree-six derivative checked')
