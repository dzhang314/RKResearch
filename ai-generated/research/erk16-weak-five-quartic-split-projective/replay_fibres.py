#!/usr/bin/env python3
"""Exact algebraic-closure test of the 49 split projective fibres."""
from hashlib import sha256
from itertools import combinations, permutations
from math import comb, prod
import sympy as s

p = 103
assert s.isprime(p)
T = [-625,3250,-6300,4840,-160,-1440,432]
x = s.Symbol("x")

def ev(f,a):
    r=0
    for c in reversed(f):
        r=(r*a+c)%p
    return r

def kernel(m):
    A=[[int(v%p) for v in row] for row in m]
    width=len(A[0])
    pivots=[]
    for t in range(width):
        i=len(pivots)
        j=next((j for j in range(i,len(A)) if A[j][t]),None)
        if j is None:
            continue
        A[i],A[j]=A[j],A[i]
        inv=pow(A[i][t],-1,p)
        A[i]=[v*inv%p for v in A[i]]
        for j,row in enumerate(A):
            if j!=i:
                c=row[t]
                A[j]=[(u-c*v)%p for u,v in zip(row,A[i])]
        pivots.append(t)
        if len(pivots)==len(A):
            break
    basis=[]
    for j in range(width):
        if j in pivots:
            continue
        a=[0]*width
        a[j]=1
        for i,t in enumerate(pivots):
            a[t]=-A[i][j]%p
        assert all(sum(u*v for u,v in zip(row,a))%p==0 for row in m)
        basis.append(a)
    return basis

def det3(H):
    return sum(
        (-1)**sum(t[i]>t[j] for i in range(3) for j in range(i+1,3))*
        prod(H[i][t[i]] for i in range(3)) for t in permutations(range(3))
    )

def minors(w):
    for rows in combinations(range(6),3):
        yield rows,det3([[w[i+j] for j in range(3)] for i in rows])

def nonzero_minor(w):
    found=next(((rows,int(m)%p) for rows,m in minors(w) if int(m)%p),None)
    assert found is not None
    return found

roots=[a for a in range(p) if ev(T,a)==0]
assert roots==[19,32,36,59,64,68]
assert all(ev([i*T[i] for i in range(1,7)],a)!=0 for a in roots)
fixed=5*pow(8,-1,p)%p
assert fixed==65 and fixed not in roots
sites=sorted([*roots,fixed])
assert all(a not in (0,1) for a in sites)
print("prime",p,"sextic roots",roots,"rational candidate",fixed)

record=[]
for u in sites:
    for v in sites:
        M=[[pow(u,i,p)*pow(i+j+2,-1,p)%p for i in range(5)] for j in (0,1)]
        M += [[sum(pow(-v,k,p)*comb(i,k)*pow(k+j+2,-1,p) for k in range(i+1))%p
               for i in range(5)] for j in (0,1)]
        B=kernel(M)
        assert 1<=len(B)<=2
        z=(1-v)%p
        beta=lambda j: pow((j+2)*(j+3),-1,p)
        def hankel(q):
            return [sum(c*(beta(i+j+2)-(u+z)*beta(i+j+1)+u*z*beta(i+j))
                        for i,c in enumerate(q))%p for j in range(8)]
        if len(B)==1:
            record.append((u,v,1,*nonzero_minor(hankel(B[0]))))
        else:
            w0,w1=map(hankel,B)
            r=nonzero_minor(w1)
            H=[a+x*b for a,b in zip(w0,w1)]
            g=s.Poly(0,x,modulus=p)
            for _,m in minors(H):
                g=s.gcd(g,s.Poly(m,x,modulus=p))
            assert g.is_one
            record.append((u,v,2,*r,1))
dims=[sum(a[2]==k for a in record) for k in (1,2)]
assert dims==[42,7] and len(record)==49
print("49 ordered pairs; kernel dimensions one and two:",*dims)
print("all finite pencils gcd 1; nonzero infinite minors; witness record SHA256",
      sha256(repr(record).encode("ascii")).hexdigest())
print("OK: no projective fibre over the algebraic closure of the residue field")
