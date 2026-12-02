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
    pairs={2:4,3:12}
    assert y[2]==y[4]==Z and y[3]==y[12]==q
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
        assert all(abs(x-y)>Cast(F(1,150))for x,y in combinations(T,2))
        assert all(v!=0 for v in data['g'])
        assert all(dot(mass,[t**j for t in T])==O/(j+1)for j in range(12))
    fold={r(14):0,r(13):8,r(2):r(4),r(3):r(12)}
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
        assert all(abs(1-rho-t)>Cast(F(1,60))for t in T) and 1-rho/2==T[9] and T[-1]==1

        assert co[idx[r(4)]]==O and co[idx[r(12)]]==O-q
        assert bo[idx[r(4)]]==mass[0]-O and bo[idx[r(12)]]==mass[8]-O
        # The first scalar actual origin transmits into the old positive Euler
        # in the physical transpose, so those histories are not simply deleted.
        assert abs(out[idx[r(1)]][idx[r(4)]])>Cast(F(1,10000))
        assert sum(w!=Z for w in bo)==13
    return out,bo

if __name__=='__main__':
    from bound import fixture,B
    A,b=physical(fixture(),B,True,F(1,1000))
    print('Actual strict 24→20, four complete row folds, every outgoing coefficient remapped')
    print('13 nonzero output weights; all physical rows distinct; active real origin to retained old Euler')
