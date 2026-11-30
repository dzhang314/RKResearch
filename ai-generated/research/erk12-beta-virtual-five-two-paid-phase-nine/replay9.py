"""Independent raw-stage leaf-graft replay; no call to quadrature or adjoint solvers."""
from base9 import F,W,FP,FQ,alg,Q,HP,POLE
from pathlib import Path
from functools import lru_cache
from math import prod
import json,gzip,hashlib

@lru_cache(None)
def n(t):return 1+sum(map(n,t))
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def forest(m):
    a=[()]
    for j in range(m):
        yield from a
        if j+1<m:a=sorted({t for u in a for t in grow(u)})
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def ev(a,x):
    z=x*0
    for v in a[::-1]:z=x*z+v
    return z
def run():
    data=gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
    d=json.loads(data);p=d['cubic']
    alg.MOD=FP([FQ(t,p[-1])for t in p]);W.V=list(map(F,d['V']))
    V=W.V[::-1];NX=[F(3),-V[1],V[1]*V[1]-2*V[2]]
    trace=lambda x:dot(W(x).a,NX)
    A=[list(map(F,a))for a in d['A']]
    p,b,c,s,e=(list(map(F,d[v]))for v in ('p','b','c','S','endpoint'))
    Z=list(map(W,d['az']));E=list(map(W,d['extra']))
    pz,bz,sz,ez=map(W,[d[v]for v in ('pz','bz','Sz','endpoint_z')])
    q=F(d['b20']);X=W([0,1]);L=list(map(F,d['L']));P=list(map(F,d['P']))
    assert len(A)==len(p)==len(b)==len(c)==len(s)==len(e)==16 and len(Z)==11 and len(E)==5
    assert all(len(a)==i for i,a in enumerate(A))
    assert all(p[i]and b[i]for i in [0,6,7,8]+list(range(10,16)))
    assert all(not p[i]and not b[i]for i in [1,2,3,4,5,9])
    assert q==Q(1,42)
    assert [sum(a,F(0))+(trace(E[i-11])if i>=11 else 0)for i,a in enumerate(A)]==c
    assert sum(Z,W(0))==X and sum(e,F(0))+trace(ez)==1
    adj=[sum(b[i]*A[i][j]for i in range(j+1,16))+(trace(bz*Z[j])if j<11 else 0)+q*e[j]for j in range(16)]
    assert adj==p and sum((u*v for u,v in zip(E,b[11:],strict=True)),W(0))+ez*q==pz
    assert [u*(1-x)for u,x in zip(b,c,strict=True)]==p and bz*(1-X)==pz
    U=list(map(Q,['-1/2','-1','1/2']));e0=Q(1,2)
    vf=[F(0)]*6+[F((e0-POLE)*u)for u in U]+[ev(HP,x)for x in c[9:]]
    wf=[F(0)]*6+list(map(F,U))+[ev(HP,x)/(x-POLE)for x in c[9:]]
    vz=ev(HP,X);wz=vz/(X-POLE)
    D={};C={};counts=[0]*6
    B=lambda f,g,h:dot(b,f)+trace(bz*g)+q*h
    H=lambda f,g:dot(p,f)+trace(pz*g)
    u=tuple(sorted(((((),)*5),(),(),())))
    v=((((),)*8),)
    for t in forest(12):
        k=n(t);flat=all(n(a)<=5 for a in t)
        if k>10 and not flat and t!=(u,):continue
        f=[prod(C[a][0][i]for a in t)for i in range(16)]
        g=prod((C[a][1]for a in t),start=W(1))
        h=prod((C[a][2]for a in t),start=F(1))
        if k<=9:assert H(f,g)==Q(1,k*(k+1));counts[0]+=1
        if k<=10:assert B(f,g,h)==Q(1,k);counts[1]+=1
        if k<=8:assert not (dot(s,f)+trace(sz*g));counts[4]+=1
        if k<=7:assert not (dot(s,[x*a for x,a in zip(c,f,strict=True)])+trace(sz*X*g));counts[5]+=1
        if flat:
            assert B(f,g,h)==Q(1,k);counts[2]+=1
            if k<=11:assert H(f,g)==Q(1,k*(k+1));counts[3]+=1
        if t==u:
            fail=H(f,g)-Q(1,110)
            assert fail
        if t==v:
            fail2=H(f,g)-Q(1,110)
            assert fail2==9*F(d['Q'][-1]) and fail2
        if t==(u,):assert B(f,g,h)-Q(1,11)==10*fail
        if k>9 and t!=u:continue
        cf=[k*(sum(u*f[j]for j,u in enumerate(a))+(trace(E[i-11]*g)if i>=11 else 0))for i,a in enumerate(A)]
        cg=k*sum((u*v for u,v in zip(Z,f[:11],strict=True)),W(0))
        ch=k*(dot(e,f)+trace(ez*g))
        C[t]=cf,cg,ch
        if k<=5:
            rs=2*(cf[8]-F(e0)**k)
            aa=((cf[9]-c[9]**k)/wf[9]-rs)/(c[9]-e0)
            bb=rs-(e0-POLE)*aa
            assert all(cf[j]==c[j]**k+aa*vf[j]+bb*wf[j]for j in range(6,16))
            assert cg==X**k+vz*aa+wz*bb and ch==1
            if k<=4:assert not aa and not bb
    assert counts==[486,1205,913,572,200,85]
    print('Independent raw leaf-graft counts p9, ordinary10, flat12, shifted-flat11, S8, SC7:',*counts,flush=True)
    print('Strict physical 20 rows, exact bA=p, actual signed H/K primitive reconstruction and explicit p10/b11 failures.')
    print('Canonical decompressed SHA-256',hashlib.sha256(data).hexdigest())

if __name__=='__main__':run()
