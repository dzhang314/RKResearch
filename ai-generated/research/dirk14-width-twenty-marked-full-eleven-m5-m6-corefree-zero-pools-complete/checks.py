#!/usr/bin/env python3
"""Fixed proper-grid confluence: cubic-minor coefficient spans have rank six."""
import sys
from itertools import combinations,permutations
from math import isqrt
mode=sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")
D=[1,-27,225,-825,1485,-1287,429]

def ev(f,x,p):
    if mode=="direct":return sum(v*pow(x,k,p) for k,v in enumerate(f))%p
    a=0
    for v in reversed(f):a=(a*x+v)%p
    return a

def add(a,b,p):
    c=[0]*max(len(a),len(b))
    for j,x in enumerate(a):c[j]=(c[j]+x)%p
    for j,x in enumerate(b):c[j]=(c[j]+x)%p
    return c
def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
    return c
def scale(a,b,p):
    return [x*b%p for x in a]

def det_numeric(M,p):
    n=len(M);A=[list(row) for row in M];s=1
    for j in range(n):
        r=next((r for r in range(j,n) if A[r][j]%p),None)
        if r is None:return 0
        if r!=j:A[r],A[j]=A[j],A[r];s=-s
        u=A[j][j]%p;s=s*u%p
        for i in range(j+1,n):
            c=A[i][j]*pow(u,-1,p)%p
            A[i]=[(x-c*y)%p for x,y in zip(A[i],A[j])]
    return s%p

def det_poly(M,p):
    if mode=="standard":
        z=[0]*4
        for pi in permutations(range(3)):
            t=[(-1)**sum(pi[i]>pi[j] for i in range(3) for j in range(i+1,3))]
            for i in range(3):t=mul(t,M[i][pi[i]],p)
            z=add(z,t,p)
        return z
    # Independently reconstruct the degree-three determinant from four samples.
    vals=[det_numeric([[ev(f,x,p) for f in row] for row in M],p) for x in range(4)]
    z=[0]*4
    for x in range(4):
        num=[1];den=1
        for y in range(4):
            if y==x:continue
            num=mul(num,[-y,1],p);den=den*(x-y)%p
        z=add(z,scale(num,vals[x]*pow(den,-1,p),p),p)
    # An extra sample is a redundant interpolation check.
    assert ev(z,4,p)==det_numeric([[ev(f,4,p) for f in row] for row in M],p)
    return z

def rank_rows(M,p):
    if mode=="direct":
        return 6 if any(det_numeric([M[i] for i in ids],p)
                        for ids in combinations(range(len(M)),6)) else 0
    A=[list(row) for row in M];r=0
    for j in range(6):
        k=next((k for k in range(r,len(A)) if A[k][j]%p),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]
        u=pow(A[r][j]%p,-1,p);A[r]=[u*x%p for x in A[r]]
        for i in range(r+1,len(A)):
            c=A[i][j];A[i]=[(x-c*y)%p for x,y in zip(A[i],A[r])]
        r+=1
        if r==6:break
    return r

for p,expected in [(1237,226),(1361,1150)]:
    assert all(p%d for d in range(2,isqrt(p)+1))
    roots=[x for x in range(p) if ev(D,x,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots and 429%p
    n=0;prod=1
    for earlier in combinations(roots,4):
        for fifth in roots:
            if fifth in earlier:continue
            M=[]
            for x in earlier:
                z=(1+2*(x-fifth)*(pow(x,-1,p)+sum(pow((x-y)%p,-1,p) for y in earlier if y!=x)))%p
                M.append([[(z*pow(x,k,p)-(x-fifth)*k*pow(x,k-1,p))%p,-pow(x,k,p)%p]
                           if k else [z,-1%p] for k in range(3)])
            ms=[det_poly([M[i] for i in ids],p) for ids in combinations(range(4),3)]
            assert all(len(f)==4 and f[-1] for f in ms)
            rows=[[0]*k+f+[0]*(2-k) for f in ms for k in range(3)]
            assert rank_rows(rows,p)==6
            for f in ms:prod=prod*f[-1]%p
            n+=1
    assert n==30 and prod==expected
    print(f"Explicit fifth confluence: p={p}, roles={n}, all coefficient ranks=6, cubic leading product={prod}.")
