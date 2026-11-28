#!/usr/bin/env python3
"""Independent clique count and true uncanceled top tests on each body root."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from math import prod
from runpy import run_path
import sys
P=57649
data=Path(sys.argv[1] if len(sys.argv)>1 else 'quartic-gap-census.txt')
G={pow(k,4,P) for k in range(1,P)}
assert len(G)==14412 and G.issuperset({P-1,2,3,5,7,11,131})
A=[x for x in range(3,P) if x in G and x-1 in G and x-2 in G]
N=[sum(1<<j for j in range(i+1,len(A)) if A[j]-A[i] in G) for i in range(len(A))]
def bits(a):
    while a:
        j=(a&-a).bit_length()-1
        a&=a-1
        yield j
C=sum((W&N[k]).bit_count() for i,V in enumerate(N) for j in bits(V)
                           for W in (V&N[j],) for k in bits(W))
assert len(A)==896 and C==7815318
print('independent gap clique count',C)
def val(f,x):
    r=0
    for s in f[::-1]:r=(r*x+s)%P
    return r
def mul(f,g):
    r=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):r[i+j]=(r[i+j]+a*b)%P
    return r
def poly(roots):
    f=[1]
    for r in roots:f=mul(f,[-r,1])
    return f
def red(x):return x.numerator*pow(x.denominator,-1,P)%P
def integ(f):
    return sum(a*pow(i+1,-1,P) for i,a in enumerate(f))%P
def beta(f,i,j):
    return (-1)**j*integ([0]*i+mul(f,poly([1]*j)))%P
n=0;reg=0
for l in data.read_text().splitlines():
    if not l.startswith('body '):continue
    v=l.split()
    assert len(v)==13
    z,u,*x=map(int,v[1:7]);q=tuple(map(int,v[9:]))
    assert u==2*z%P and x==[z*y%P for y in q]
    assert z in G and all((b-a)%P in G for a,b in combinations([0,1,2,*q],2))
    B=poly((z,u,*x))
    assert beta(B,1,3)==beta(B,2,3)==0
    DD={}
    for a in (z,u,*x):
        c=poly(b for b in (z,u,*x) if b!=a)
        DD[a]=-beta(c,1,3)*pow(6*a*prod(a-b for b in (z,u,*x) if b!=a),-1,P)%P
    l0,l1=beta(B,1,1),beta(B,1,2)
    n+=1
    for c,d in combinations(x,2):
        a,b=[r for r in x if r not in (c,d)]
        pp=poly((0,z,u,c,d))
        lambda_f=lambda F:(621*val(F,-z)-2125*val(F,red(Q(3,5))*z)+108000*val(F,-red(Q(1,5))*z))%P
        v,t=lambda_f(pp),lambda_f([0]+pp)
        f=mul(pp,[t,-v])
        if l1 and DD[a] and DD[b]:
            def slope(j):
                N0=lambda n:beta(poly(w for w in (z,u,*x) if w!=n),1,j)
                R=lambda n:-6*N0(n)*pow(N0p(n),-1,P)%P
                N0p=lambda n:beta(poly(w for w in (z,u,*x) if w!=n),1,3)
                return (R(b)-R(a))*pow(b-a,-1,P)%P
            W=(
              10*l0*beta(f,0,3)-30*l1*beta(f,0,2)+(l0*slope(2)-l1*slope(1))*beta(f,0,5)
            )%P
            assert W!=0
            reg+=1
        else:
            # Degenerate residues use the exact canceled determinant formula.
            P4=poly((z,u,c,d))
            a0,a1,a2,a3=(beta(P4,k,3) for k in range(1,5))
            H=a0*a2-a1*a1
            N=a0*a3-a1*a2
            T=a1*a3-a2*a2
            u0,u1,u2=(beta(P4,k,1) for k in range(1,4))
            v0,v1,v2=(beta(P4,k,2) for k in range(1,4))
            J1=H*u2-N*u1+T*u0
            J2=H*v2-N*v1+T*v0
            θ=u2*(a1*v0-a0*v1)-v2*(a1*u0-a0*u1)+a2*(u0*v1-u1*v0)
            W=10*J1*beta(f,0,3)-30*J2*beta(f,0,2)+6*θ*beta(f,0,5)
            assert W%P!=0
assert n==28
print('all',n,'retained bodies and',6*n,'late pairs; independent original-slope regular checks',reg)
