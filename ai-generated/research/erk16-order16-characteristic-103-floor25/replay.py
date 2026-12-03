#!/usr/bin/env python3
"""Reconstruct the two paid determinant tapes in F_(103^2) exactly."""
from contextlib import redirect_stdout
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

import numpy as np
import sympy as sp

peer = Path(__file__).resolve().parent.parent / "erk16-weak-pencil-exterior-power-exits" / "replay.py"
with redirect_stdout(io.StringIO()):
    prior = run_path(str(peer))
CASES = prior["CASES"]
compile_wedges = prior["compile_wedges"]
p = 103
nonsquare = -1
assert sp.isprime(p) and pow(nonsquare,(p-1)//2,p)==p-1

def add(u,v):
    return ((u[0]+v[0])%p,(u[1]+v[1])%p)

def sub(u,v):
    return ((u[0]-v[0])%p,(u[1]-v[1])%p)

def mul(u,v):
    return ((u[0]*v[0]+nonsquare*u[1]*v[1])%p,(u[0]*v[1]+u[1]*v[0])%p)

def inverse(u):
    scalar=pow((u[0]*u[0]-nonsquare*u[1]*u[1])%p,-1,p)
    result=(u[0]*scalar%p,-u[1]*scalar%p)
    assert mul(u,result)==(1,0)
    return result

def power(x,n):
    a=(1,0)
    for _ in range(n):
        a=mul(a,x)
    return a

def polynomial_value(f,x):
    res=(0,0)
    for c in reversed(f):
        res=add(mul(res,x),c)
    return res

def determinant(U,V):
    U=U.copy()%p
    V=V.copy()%p
    z=(1,0)
    for i in range(len(U)):
        sites=np.flatnonzero((U[i:,i]!=0)|(V[i:,i]!=0))
        if not len(sites):
            return (0,0)
        j=i+int(sites[0])
        if i!=j:
            U[[i,j]]=U[[j,i]]
            V[[i,j]]=V[[j,i]]
            z=sub((0,0),z)
        pivot=(int(U[i,i]),int(V[i,i]))
        z=mul(z,pivot)
        h=inverse(pivot)
        left,right=U[i+1:,i],V[i+1:,i]
        A=(left*h[0]+nonsquare*right*h[1])%p
        B=(left*h[1]+right*h[0])%p
        Ur,Vr=U[i,i+1:],V[i,i+1:]
        U[i+1:,i+1:] = (U[i+1:,i+1:]-A[:,None]*Ur[None,:]-nonsquare*B[:,None]*Vr[None,:])%p
        V[i+1:,i+1:] = (V[i+1:,i+1:]-A[:,None]*Vr[None,:]-B[:,None]*Ur[None,:])%p
    return z

def sample(x,J,S,h,C):
    n=len(J)-1
    ja=polynomial_value([(c,0) for c in J],x)
    sa=polynomial_value([(c,0) for c in S],x)
    f=[sub(mul(ja,(s,0)),mul(sa,(j,0))) for j,s in zip((*J,0),S)]
    t=[(0,0)]*(n+1)
    t[n]=f[n+1]
    for i in range(n-1,-1,-1):
        t[i]=add(f[i+1],mul(x,t[i+1]))
    assert add(f[0],mul(x,t[0]))==(0,0)
    v=[mul(t[i],power(x,i)) for i in range(n+1)]
    out=[]
    for j in range(2):
        U=C[j,0].copy()
        V=np.zeros(U.shape,dtype=np.int64)
        U[:,h]*=v[n][0]
        V[:,h]=C[j,0][:,h]*v[n][1]
        for i in range(n):
            U+=v[i][0]*C[j,i+1]
            V+=v[i][1]*C[j,i+1]
        out.append(determinant(U,V))
    return out

def interpolate(xs,values):
    ys=list(values)
    for k in range(1,len(ys)):
        for j in range(len(ys)-1,k-1,-1):
            ys[j]=mul(sub(ys[j],ys[j-1]),inverse(sub(xs[j],xs[j-k])))
    c=[ys[-1]]
    for i in range(len(ys)-2,-1,-1):
        c=[sub(t,mul(xs[i],s)) for t,s in zip([(0,0)]+c,c+[(0,0)])]
        c[0]=add(c[0],ys[i])
    return c

for packet,expected in zip(CASES,(40,54)):
    name,k,kind,J,S,_,_=packet
    n=len(J)-1
    h,size,C=compile_wedges(n,k)
    deg=2*n*len(h)
    clocks=[(i%p,i//p) for i in range(deg+1)]
    assert len(set(clocks))==deg+1
    samples=zip(*(sample(x,J,S,h,C) for x in clocks))
    polys=[interpolate(clocks,z) for z in samples]
    assert all(v==0 for f in polys for _,v in f)
    for j,f in enumerate(polys):
        lead=pow(J[-1]*S[-1],len(h),p)*pow(420//(k+2+j),size,p)%p
        assert lead!=0 and f[-1]==(lead,0)
    extra=((deg+1)%p,(deg+1)//p)
    assert [polynomial_value(f,extra) for f in polys]==sample(extra,J,S,h,C)
    X=sp.Symbol("a")
    ff=[sp.Poly.from_list([u for u,_ in f[::-1]],X,modulus=p) for f in polys]
    assert all(f.degree()==deg for f in ff)
    assert sp.gcd(*ff).is_one and int(sp.resultant(*ff))%p==expected
    hashes=[sha256(",".join(str(u) for u,_ in f).encode("ascii")).hexdigest() for f in polys]
    print(name,"characteristic",p,"degree",deg,"resultant",expected,"coefficient SHA256",*hashes)
print("OK: both scalar companion gates pass at the fully split prime")
