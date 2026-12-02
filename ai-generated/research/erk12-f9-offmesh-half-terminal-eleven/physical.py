"""Exact 24-to-20 physical row assembly, with one off-mesh forward horizon."""
from model import ev, I, dot
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from itertools import combinations
import os
RDIR=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
FWD=RDIR/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(FWD.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'

def physical(data,Cast=F,check=True,minmass=F(1,200)):
    rho,T,q,mass,L=(data[z] for z in ('rho','T','q','mass','R'))
    D=run_path(str(FWD))
    A,P,_=D['front']()
    Z,O=Cast(0),Cast(1)
    A=[[Cast(x)*rho for x in row]for row in A]
    P=[[Cast(x)/rho**j for x in r]for j,r in enumerate(P)]
    eco=lambda t:[ev(r,t)for r in zip(*P)]
    ip=lambda t:[ev(I(r),t)for r in zip(*P)]
    e=lambda j:[Cast(int(i==j))for i in range(9)]
    nF,nR=9,15
    n=nF+nR
    pad=lambda p,k:p+[Z]*(k-len(p))
    assert eco(Z)==e(0) and eco(rho)==e(7) and eco(rho/2)==e(8)
    assert ip(rho)==pad(A[7],9) and ip(rho/2)==pad(A[8],9)
    V=[[q*x for x in row]for row in L]
    y=[Z,q,Z,q]+T
    X=[1-t for t in y]
    w=[O,O,-O,-O]+mass
    pairs={2:7,3:9}
    assert y[2]==y[7]==Z and y[3]==y[9]==q
    for m,j in pairs.items():
        for i in range(j+1,nR):
            z=V[i][j]*w[m]/w[j]
            V[i][m]+=z
            V[i][m-2]-=z
        for i in range(nR):
            assert (V[i][m] if i>m else Z)/w[m]==(V[i][j] if i>j else Z)/w[j]
    assert [sum(z) for z in V]==y
    r=lambda i:n-1-i
    for i in range(nR-1,-1,-1):
        t=[w[j]*V[j][i]/w[i]for j in range(nR-1,i,-1)]
        pi=[a-dot(t,[eco(X[j])[l]for j in range(nR-1,i,-1)])for l,a in enumerate(ip(X[i]))]
        A.append(pi+t)
    assert [len(p)for p in A]==list(range(n))
    B=[Z]*nF+w[::-1]
    C=[sum(A[i])for i in range(nF)]+X[::-1]
    if check:
        assert C==[sum(row)for row in A]
        assert all(abs(v)>Cast(minmass)for v in mass)
        assert all(abs(x-y)>Cast(F(1,40))for x,y in combinations(T,2))
        assert all(v!=0 for v in data['g'])
        assert all(dot(mass,[t**j for t in T])==O/(j+1)for j in range(12))
    fold={r(14):0,r(13):8,r(2):r(7),r(3):r(9)}
    out=[];bo=[];co=[]; idx={}
    for i,row in enumerate(A):
        rr=[Z]*len(out)
        for j,a in enumerate(row):
            rr[idx[j]]+=a
        if i in fold:
            j=idx[i]=idx[fold[i]]
            assert rr==pad(out[j],len(out)) and co[j]==C[i]
            bo[j]+=B[i]
        else:
            idx[i]=len(out)
            out.append(rr);bo.append(B[i]);co.append(C[i])
    assert len(out)==20 and [len(p)for p in out]==list(range(20))
    if check:
        assert all(pad(out[i],20)!=pad(out[j],20)for i,j in combinations(range(20),2))
        assert 1-rho not in T and 1-rho/2==T[9] and T[-1]==1
        assert co[idx[r(9)]]==1-q and co[idx[r(7)]]==1
        assert bo[idx[r(9)]]==mass[5]-O and bo[idx[r(7)]]==mass[3]-O
        assert any(out[idx[r(7)]][idx[r(i)]] for i in (8,9,10))
        assert any(out[idx[r(9)]][idx[r(i)]] for i in (10,11,12))
        assert sum(w!=Z for w in bo)==13
    return out,bo

if __name__=='__main__':
    import json,sys
    from fixture import fixture
    A,b=physical(fixture())
    if sys.argv[1:]==['--emit']:
        print(json.dumps(dict(A=[[str(a)for a in row]for row in A], b=list(map(str,b))),indent=2))
    else:
        assert not sys.argv[1:]
        print('Exact strict 24→20: four complete incoming-row folds; both signed companions have real outgoing reads')
        print('The forward horizon X=4/3 is off scalar mesh; the sole nonorigin forward fold is X=2/3')
        print('13 nonzero physical weights; all 20 literal rows pairwise distinct')
