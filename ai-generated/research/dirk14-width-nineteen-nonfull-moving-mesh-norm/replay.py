#!/usr/bin/env python3
"""Independent stdlib compound wedge, modular linear elimination, and dense checks."""
import json
from fractions import Fraction
from itertools import combinations
from math import comb,factorial,isqrt
from pathlib import Path

sets=list(combinations(range(7),4))
rowcode={sum(1<<k for k in I):j for j,I in enumerate(sets)}

def horner(q,x,p):
    answer=0
    for c in reversed(q): answer=(answer*x+c)%p
    return answer

def monic_right(n,p):
    # Direct rational reflection of the Rodrigues coefficients.
    leading=Fraction(factorial(2*n+1),factorial(n+1))
    coeff=[Fraction(0) for i in range(n+1)]
    for j in range(n+1):
        t=Fraction((-1)**j*comb(n,j)*factorial(n+1+j),factorial(1+j))/leading
        for k in range(j+1): coeff[k]+=t*(-1)**k*comb(j,k)
    assert coeff[-1]==1
    return [int(c.numerator*pow(c.denominator,-1,p)%p) for c in coeff]

def drop_known_root(f,u,p):
    q=[0]*(len(f)-1)
    q[-1]=f[-1]
    for j in range(len(q)-2,-1,-1): q[j]=(f[j+1]+u*q[j+1])%p
    assert (f[0]+u*q[0])%p==0
    return q

def determinant(mat,p):
    n=len(mat)
    out=1
    for k in range(n):
        j=next((i for i in range(k,n) if mat[i][k]%p), None)
        if j is None: return 0
        if j!=k:
            mat[j],mat[k]=mat[k],mat[j]
            out=-out
        pivot=mat[k][k]%p
        out=out*pivot%p
        inv=pow(pivot,-1,p)
        row=mat[k]
        for i in range(k+1,n):
            a=mat[i][k]*inv%p
            if a:
                rr=mat[i]
                for j in range(k+1,n): rr[j]=(rr[j]-a*row[j])%p
    return out%p

def evaluate_norms(j6,j7,u,p):
    h=horner(j6,u,p)
    if u in (0,1) or h==0: return
    alpha=horner(j7,u,p)*pow(h,-1,p)%p
    reduced=drop_known_root([(j7[k]-alpha*j6[k])%p for k in range(7)]+[1],u,p)
    R=[(-reduced[0])%p]+[(reduced[k-1]-reduced[k])%p for k in range(1,6+1)]
    assert len(R)==7 and reduced[-1]==1
    shifts=[[420//(k+e+1)*pow(u,k,p)%p for k in range(5)] for e in (0,1)]
    mats=[[[0]*35 for i in range(35)] for e in (0,1)]
    for col,S in enumerate(sets):
        exterior={(0,0):1}
        for j in S:
            taps=[(j,1,1),(j+1,0,-1)] if j<6 else [(6,1,1)]+[(l,0,r) for l,r in enumerate(R)]
            next_exterior={}
            for (rows,degree),weight in exterior.items():
                for l,d,v in taps:
                    if (rows>>l)&1: continue
                    key=(rows|(1<<l),degree+d)
                    sign=-1 if (rows>>(l+1)).bit_count()%2 else 1
                    next_exterior[key]=(next_exterior.get(key,0)+sign*weight*v)%p
            exterior={k:v for k,v in next_exterior.items() if v}
        for (mask,k),v in exterior.items():
            for e in (0,1):
                i=rowcode[mask]
                mats[e][i][col]=(mats[e][i][col]+v*shifts[e][k])%p
    return tuple(determinant(mat,p)*pow(h,20,p)%p for mat in mats)

def addproduct(acc,a,b,p):
    for i,x in enumerate(a):
        for j,y in enumerate(b): acc[i+j]=(acc[i+j]+x*y)%p

path=Path(__file__).with_name('moving_norm_receipt.json')
receipts=json.loads(path.read_text())
assert [r['prime'] for r in receipts]==[1009,1013,1019]
for rec in receipts:
    p=rec['prime']
    F,G,U,V=[rec[x] for x in ('F','G','U','V')]
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert all(0<=x<p for a in (F,G,U,V) for x in a)
    assert len(F)==len(G)==261 and len(U)<=261 and len(V)<=261
    assert (F[-1],G[-1])==tuple(pow(420//(5+e),35,p) for e in (0,1))
    buf=[0]*521
    addproduct(buf,F,U,p)
    addproduct(buf,G,V,p)
    assert buf==[1]+[0]*520
    j6,j7=monic_right(6,p),monic_right(7,p)
    used=0
    for u in range(2,p):
        got=evaluate_norms(j6,j7,u,p)
        if got is None: continue
        assert got==(horner(F,u,p),horner(G,u,p)),(p,u,got)
        used+=1
        if used==267: break
    assert used==267
    print(p,'independent whole compound norm evaluations',used,'each; degrees 260 and Bezout 1')
