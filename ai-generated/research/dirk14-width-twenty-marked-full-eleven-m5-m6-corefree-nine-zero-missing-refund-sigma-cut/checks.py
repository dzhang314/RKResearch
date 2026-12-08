#!/usr/bin/env python3
"""Exact split-prime comparison of two distinct unseen proper cardinals."""
import sys
from itertools import permutations
from math import isqrt
mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
D=[1,-27,225,-825,1485,-1287,429];G=[0,*D]

def ev(f,x,p):
    if mode=="direct":
        return sum(v*pow(x,k,p) for k,v in enumerate(f))%p
    a=0
    for v in reversed(f): a=(a*x+v)%p
    return a

def div(f,a,p):
    if mode=="direct":
        w=[z%p for z in f];q=[0]*(len(w)-1)
        for k in range(len(q)-1,-1,-1):
            q[k]=w[k+1];w[k]=(w[k]+a*q[k])%p;w[k+1]=0
        assert not any(w)
        return q
    q=[f[-1]%p]
    for z in f[-2:0:-1]:q.append((z+a*q[-1])%p)
    assert (f[0]+a*q[-1])%p==0
    return q[::-1]

def J(f,x,p):
    if mode=="direct":
        return sum(v*pow(x,k+1,p)*pow(k+1,-1,p) for k,v in enumerate(f))%p
    return ev([0]+[v*pow(k+1,-1,p)%p for k,v in enumerate(f)],x,p)

def det(M,p):
    n=len(M)
    if mode=="direct":
        z=0
        for pi in permutations(range(n)):
            m=(-1)**sum(pi[i]>pi[j] for i in range(n) for j in range(i+1,n))
            for i in range(n):m=m*M[i][pi[i]]%p
            z=(z+m)%p
        return z
    M=[list(row) for row in M];z=1
    for i in range(n):
        row=next((k for k in range(i,n) if M[k][i]%p),None)
        if row is None:return 0
        if row!=i:
            M[i],M[row]=M[row],M[i];z=-z
        pivot=M[i][i]%p
        z=z*pivot%p
        for k in range(i+1,n):
            r=M[k][i]*pow(pivot,-1,p)%p
            M[k]=[(a-r*b)%p for a,b in zip(M[k],M[i])]
    return z%p

for p,ans in [(1237,946),(1361,274)]:
    assert all(p%k for k in range(2,isqrt(p)+1))
    roots=[r for r in range(p) if ev(D,r,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert D[-1]%p and all(k%p for k in range(1,8))
    product=1;count=0
    for a,b in permutations(roots,2):
        P,Q=div(G,a,p),div(G,b,p)
        assert ev(P,a,p) and ev(Q,b,p)
        rows=[]
        for c in roots:
            if c in (a,b):continue
            u=J(P,c,p);v=J(Q,c,p)
            rows.append([u,c*u%p,v,c*v%p])
        val=det(rows,p)
        assert val
        product=product*val%p;count+=1
    assert count==30 and product==ans
    print(f"Two unseen proper cardinals: p={p}, roles={count}, determinant product={product}.")
