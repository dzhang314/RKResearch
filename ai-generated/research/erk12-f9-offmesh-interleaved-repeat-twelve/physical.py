"""Exact strict interleaved raw-to-primal folds, with signed physical companion gauges."""
from model import ev,I,dot
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from itertools import combinations
from literal import IR,actual,eq
from arbnum import Ball as B
import os
RDIR=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
FWD=RDIR/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(FWD.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'

def physical(data,C=B,check=True):
    rho,T,b,mass,L,ry=(data[z]for z in ('rho','T','q','mass','R','ry'))
    F0,D,_=run_path(str(FWD))['front']()
    Z,O=C(0),C(1)
    A=[[C(x)*rho for x in row]for row in F0]
    D=[[C(x)/rho**j for x in v]for j,v in enumerate(D)]
    eco=lambda t:[ev(r,t)for r in zip(*D)]
    ip=lambda t:[ev(I(r),t)for r in zip(*D)]
    e=lambda j:[C(int(i==j))for i in range(9)]
    nF,nR=9,15
    n=nF+nR
    pad=lambda p,k:p+[Z]*(k-len(p))
    def same(u,v):
        for x,y in zip(u,v,strict=True):eq(x,y)
    for x,j in ((Z,0),(rho,7),(rho/2,8)):same(eco(x),e(j))
    same(ip(rho),pad(A[7],9));same(ip(rho/2),pad(A[8],9))
    V=[[b*x for x in row]for row in L]
    y=[b*x for x in ry]
    X=[O-t for t in y]
    w=[O,-O,mass[0],mass[1],O,-O]+mass[2:]
    nn=IR[5]
    assert nn==9
    assert len(w)==nR and y[1].v.is_zero() and y[nn].v.is_zero()
    eq(y[5],y[6])
    pairs={1:(nn,0),5:(6,4)}
    for m,(j,p) in pairs.items():
        for i in range(j+1,nR):
            z=V[i][j]*w[m]/w[j]
            V[i][m]+=z
            V[i][p]-=z
        for i in range(nR):
            eq((V[i][m] if i>m else Z)/w[m],(V[i][j] if i>j else Z)/w[j])
    same([sum(z)for z in V],y)
    irev=lambda i:n-1-i
    for i in range(nR-1,-1,-1):
        v=[w[j]*V[j][i]/w[i]for j in range(nR-1,i,-1)]
        p=[a-dot(v,[eco(X[j])[l]for j in range(nR-1,i,-1)])for l,a in enumerate(ip(X[i]))]
        A.append(p+v)
    assert [len(r)for r in A]==list(range(n))
    W=[Z]*nF+w[::-1]
    clocks=[sum(A[i])for i in range(nF)]+X[::-1]
    same(clocks,[sum(row)for row in A])
    fold={irev(14):0,irev(13):8,irev(1):irev(nn),irev(5):irev(6)}
    out=[];bo=[];co=[];idx={}
    for i,row in enumerate(A):
        rr=[Z]*len(out)
        for j,a in enumerate(row):
            rr[idx[j]]+=a
        if i in fold:
            j=idx[i]=idx[fold[i]]
            same(rr,pad(out[j],len(out)));eq(co[j],clocks[i])
            bo[j]+=W[i]
        else:
            idx[i]=len(out);out.append(rr);bo.append(W[i]);co.append(clocks[i])
    assert len(out)==20 and [len(r)for r in out]==list(range(20))
    eq(co[idx[irev(4)]],co[idx[irev(6)]])
    assert idx[irev(4)]!=idx[irev(6)]
    if check:
        E=lambda x:x
        assert len([w for w in bo if bool(w)])==13
        assert all(any(bool(x-y)for x,y in zip(pad(out[i],20),pad(out[j],20),strict=True))for i,j in combinations(range(20),2))
        assert all(abs(E(m))>B(F(28,10000))for m in mass)
        assert all(abs(E(t-(1-rho)))>B(F(7,100))for t in T)
        assert all(abs(E(x-y))>B(F(69,10000))for x,y in combinations(T,2))
        assert all(v for v in data['g'])
        for j in range(12):eq(dot(mass,[t**j for t in T]),O/(j+1))
        assert abs(E(data['d'][4]-data['d'][6]))>B(F(46,10000))
        hi=max(abs(x)for row in out for x in row)
        assert C(46030)<hi<C(46031)
        assert sum(q>C(0)for q in bo)==8 and sum(q<C(0)for q in bo)==5
        print("Physical maximum |A| in (46030,46031); output signs: 8 positive and 5 negative")
    return out,bo

if __name__=='__main__':
    x=actual(verbose=False)
    A,b=physical(x)
    print('Exact strict interleaved 24→20, four complete physical row folds and 13 live weights')
    print('Old and actual scalar b remain distinct physical same-clock rows and genuinely different d')
