#!/usr/bin/env python3
"""Exact characteristic-zero exterior-compound determinants; python-flint 0.9."""
from fractions import Fraction as F
from itertools import combinations,permutations
from math import comb,lcm
from flint import fmpz_poly as Z
X=Z([0,1])
def shifted_x(n):
    leading=comb(2*n+1,n)
    return [F((-1)**(n-k)*comb(n,k)*comb(n+1+k,n),leading) for k in range(n+1)]
p=shifted_x(7); q=shifted_x(8)
for n,f in [(7,p),(8,q)]:
    assert f[-1]==1
    assert all(sum(v/F(i+j+2) for i,v in enumerate(f))==0 for j in range(n))
eta=sum(q)/sum(p)
r=[*q]
for j,c in enumerate(p):r[j]-=eta*c
b=[F(0)]*len(p);b[-1]=r[-1]
for j in range(len(p)-2,-1,-1): b[j]=r[j+1]+b[j+1]
assert r[0]+b[0]==0
assert b[-1]==1
assert all(sum(v*(F(1,i+j+2)-F(1,i+j+3)) for i,v in enumerate(b))==0
           for j in range(7))
D=lcm(*(v.denominator for v in [*p,*b]))
p=Z([int(v*D) for v in p]); b=Z([int(v*D) for v in b])
z=lambda:Z(0)
gt=[p*b[j]-b*p[j] for j in range(8)]
k=[z() for j in range(7)]; k[6]=gt[7]
for j in range(5,-1,-1): k[j]=gt[j+1]+X*k[j+1]
assert gt[0]+X*k[0]==0
D=k[6]
assert D.degree()==6 and max(f.degree() for f in k)==6
A=[[z() for j in range(6)] for i in range(6)]
for i in range(1,6): A[i][i-1]=D
for i in range(6): A[i][5]=-k[i]
I=list(combinations(range(6),3))
perms=list(permutations(range(3)))
sig=lambda perm:(-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
def compound(R,C):
    T=[z() for i in range(4)]
    for v in perms:
        vals=[(int(R[j]==C[v[j]]),A[R[j]][C[v[j]]]) for j in range(3)]
        if any(not e and not f for e,f in vals):continue
        t=[Z(sig(v))]
        for e,f in vals:
            u=[z() for j in range(len(t)+1)]
            for j,d in enumerate(t):
                if e:u[j]+=d
                if f:u[j+1]+=d*f
            t=u
        for i,d in enumerate(t): T[i]+=d
    return T
E=[[compound(R,C) for C in I] for R in I]
def det(B):
    s=1; d=Z(1); n=len(B)
    for i in range(n-1):
        if not B[i][i]:
            j=next((j for j in range(i+1,n) if B[j][i]),None)
            if j is None:return z()
            B[i],B[j]=B[j],B[i];s=-s
        a=B[i][i]
        for j in range(i+1,n):
            b=B[j][i]
            for k in range(i+1,n):
                v,r=divmod(a*B[j][k]-b*B[i][k],d)
                assert r==0
                B[j][k]=v
            B[j][i]=z()
        d=a
    return s*B[-1][-1]
G=[]
for j in range(2):
    L=lcm(*(j+i+2 for i in range(4))); XD=D*X
    T=[(-1)**i * (L//(j+5-i)) * XD**(3-i) for i in range(4)]
    f=det([[sum(e*t for e,t in zip(q,T)) for q in row] for row in E])
    assert f.degree()==420
    # Division by primitive(D) is legal on the paid D(a) != 0 chart.
    primitive, rem = divmod(D,Z(D.content()))
    assert rem==0
    f, rem=divmod(f,primitive**50)
    assert rem==0 and f.degree()==120 and f.gcd(primitive).degree()==0
    print(f"moment {j}: exact norm degree 420, cleared D^50, degree 120")
    G.append(f)
g=G[0].gcd(G[1])
assert g.degree()==0
print("characteristic-zero remainder gcd is a nonzero constant")