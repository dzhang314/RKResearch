#!/usr/bin/env python3
"""Certified CRT reconstruction and exact paid gcds for compound norms."""
from contextlib import redirect_stdout
from hashlib import sha256
from itertools import combinations
from math import gcd, prod
import argparse
import io
from pathlib import Path
from runpy import run_path
import sys

import numpy as np
import sympy as s
from sympy.polys import euclidtools as ET
from sympy.polys.domains import ZZ

sys.set_int_max_str_digits(0)
F=Path(__file__).resolve().parent
# The research bundle and published sibling can both supply these exact inputs.
src=F.parent/"erk16-weak-pencil-exterior-power-exits"/"replay.py"
with redirect_stdout(io.StringIO()):
    d=run_path(str(src))
CASES=d["CASES"]
wedges=d["compile_wedges"]
interpolate=d["interpolate"]
det_mod=d["det_mod"]
ev=d["evaluate"]
paid=[2,3,5,7,11,13]
p0=10**9-11000
def strip(n):
    assert n>0
    for p in paid:
        while n%p==0:
            n//=p
    return n
def digest(seq):
    return sha256(",".join(map(str,seq)).encode("ascii")).hexdigest()

def rational_data(J,S):
    n=len(J)-1
    J=(*J,0)
    f=[[s*jc-j*sc for jc,sc in zip(J,S)] for j,s in zip(J,S)]
    # f_k(a) are coefficients of J(a)S(X)-S(a)J(X).
    T=[None]*(n+1)
    T[n]=f[n+1]
    for i in range(n-1,-1,-1):
        nxt=[0]+T[i+1]
        T[i]=[a+b for a,b in zip(f[i+1],nxt[:len(f[i+1])])]+nxt[len(f[i+1]):]
    assert all(a==0 for a in [a+b for a,b in zip(f[0],([0]+T[0])[:len(f[0])])]+T[0][len(f[0])-1:])
    return [[0]*i+t for i,t in enumerate(T)]

def sample(a,p,J,S,h,compiled):
    n=len(J)-1
    ja,sa=ev(J,a,p),ev(S,a,p)
    f=[(ja*s-sa*j)%p for j,s in zip((*J,0),S)]
    t=[0]*(n+1)
    t[n]=f[n+1]
    for i in range(n-1,-1,-1):
        t[i]=(f[i+1]+a*t[i+1])%p
    assert (f[0]+a*t[0])%p==0
    v=[t[i]*pow(a,i,p)%p for i in range(n+1)]
    out=[]
    for C in compiled:
        M=C[0].copy()
        M[:,h]*=v[n]
        for i in range(n):
            M+=v[i]*C[i+1]
        out.append(det_mod(M,p))
    return out

def norm_bound(J,S,h,compiled):
    v=rational_data(J,S)
    n=len(v)-1
    cap=max(map(len,v))
    v=[p+[0]*(cap-len(p)) for p in v]
    assert all(not any(q[2*n+1:]) for q in v)
    def bound(C):
        size=len(C[0])
        counts=[]
        for col in range(size):
            if col not in h:
                assert np.all(C[1:,:,col]==0)
                counts.append(sum(abs(int(C[0,r,col])) for r in range(size)))
                continue
            c=0
            for row in range(size):
                a=[int(C[0,row,col])*b for b in v[n]]
                for i in range(n):
                    if C[i+1,row,col]!=0:
                        a=[x+int(C[i+1,row,col])*y for x,y in zip(a,v[i])]
                c+=sum(map(abs,a))
            counts.append(c)
        return prod(counts)
    # Polynomial l1 norm is submultiplicative; expanding by permutations
    # is bounded by the product of all column l1 sums.
    return [bound(C) for C in compiled]

def norm_polynomials(packet,weights):
    name,k,kind,J,S,base_res,receipts=packet
    n=len(J)-1
    h,size,CC=wedges(n,k)
    degree=2*n*len(h)
    C=[a*CC[0]+b*CC[1] for a,b in weights]
    bounds=norm_bound(J,S,h,C)
    expect=[(J[-1]*S[-1])**len(h)*(a*(420//(k+2))+b*(420//(k+3)))**size for a,b in weights]
    assert all(expect) and all(bounds)
    print(name,"integer norm degrees",degree,"bound bit lengths",[b.bit_length() for b in bounds],flush=True)
    base=1
    P=[[0]*(degree+1) for _ in C]
    p=p0
    count=0
    while base<=2*max(bounds):
        p=int(s.nextprime(p))
        assert p<10**9
        pp=[interpolate(v,p) for v in zip(*(sample(a,p,J,S,h,C) for a in range(degree+1)))]
        assert [f[-1] for f in pp]==[e%p for e in expect]
        assert [ev(f,degree+2,p) for f in pp]==sample(degree+2,p,J,S,h,C)
        n_inv=pow(base,-1,p)
        for j,f in enumerate(pp):
            P[j]=[b+base*((a-b)*n_inv%p) for a,b in zip(f,P[j])]
        base*=p
        count+=1
        if count%10==0:
            print("CRT prime count",count,"product bits",base.bit_length(),flush=True)
    P=[[a if 2*a<base else a-base for a in pp] for pp in P]
    assert all(all(abs(a)<=b for a in pp) for pp,b in zip(P,bounds))
    assert [f[-1] for f in P]==expect
    print("certified reconstruction prime count",count,"product bits",base.bit_length(),flush=True)
    for p in (103,1009,1013):
        for a in (0,1,2,11,degree+4):
            assert [ev(f,a,p) for f in P]==sample(a,p,J,S,h,C)
    return P

def resultants(P):
    P=[list(reversed(f)) for f in P]
    for i,f in enumerate(P):
        g=gcd(*f)
        unit=g//strip(g)
        P[i]=[v//unit for v in f]
        print("determinant",i,"paid coefficient content bits",unit.bit_length(),
              "unpaid coefficient content",strip(g),"stripped polynomial digest",digest(P[i]),flush=True)
    G=0
    for i,j in [(0,1),(0,2),(1,3),(2,3),(0,3),(1,2)]:
        r=abs(int(ET.dup_resultant(P[i],P[j],ZZ)))
        assert r
        raw=strip(r)
        G=gcd(G,raw)
        print("resultant",i,j,"digits",len(str(r)),"unpaid gcd digits",len(str(G)),
              "full-resultant SHA256",digest([r]),flush=True)
        if len(str(G))<201:
            print("unpaid gcd",G,flush=True)
        if G==1:
            break
    print("final unpaid gcd",G,flush=True)
    return G

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument("case",choices=["four","five"])
    parser.add_argument("--reconstruct-only",action="store_true")
    a=parser.parse_args()
    P=norm_polynomials(CASES[0 if a.case=="four" else 1],[(1,0),(0,1),(1,1),(1,-1)])
    if not a.reconstruct_only:
        resultants(P)
