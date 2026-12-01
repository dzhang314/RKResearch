"""Literal moving-pilot fold, free independent horizon and a true first withheld tree."""
from fractions import Fraction as F
from pathlib import Path
import runpy
from pilot_rows import pilot
from head import ROOT,I,ev,ip,dot,boxes,lift
OLD=runpy.run_path(str(ROOT/'erk12-twenty-r5-moving-jacobi-depth-four'/'physical.py'))
old,pad,plus,s,fput=[OLD[k]for k in ('old','pad','plus','s','fput')]
def run():
    Q,Y,lam=boxes()
    fol=4; active=(1,2,3,5,6,7)
    meet=(0,fol,*active)
    oldlabs=[0,2,3,7,5]
    olda,DR=old(Y[2],Y[3],Y[7],Y[5])
    R=olda+[pad(v,5+i)for i,v in enumerate(olda)]
    w=[I(1)]*5+[I(-1)]*5+[lam[i]for i in meet]
    p=pilot(Y,lam,Q,fol,active,7,5)
    l=active[0]
    O=pad(s(fput(DR,Y[l],0),-1),18)
    O[10+meet.index(l)]=I(1)
    for j,k in enumerate(oldlabs):
        if k==l:O[j]+=1/lam[l];O[5+j]-=1/lam[l]
    for lab in meet:
        rr=pad(fput(DR,Y[lab],1),18)
        if lab in active and lab!=l:
            rr=plus(rr,s(O,p['gu'][active.index(lab)]/lam[lab]))
        assert all(v.l==v.u==0 for v in rr[len(R):])
        R.append(rr[:len(R)])
    y=[Y[i]for i in oldlabs]*2+[Y[i]for i in meet]
    e=1-Y[fol]
    th=I(F(3)-F(1,10**16),F(3)+F(1,10**16))
    A,D,J,g=lift(e,th)
    clock=[sum(v,I(0))for v in A];pr=[]
    for i in range(17,-1,-1):
        x=1-y[i]
        t=[w[j]*R[j][i]/w[i]for j in range(17,i,-1)]
        a=fput(D,x,1)
        for v,u in zip(t,pr,strict=True):a=plus(a,s(fput(D,u,0),-v))
        A.append(a+t);clock.append(x);pr.append(x)
    raw=lambda j:9+17-j
    alias={raw(10):7,raw(11):8}
    for i,j in enumerate(oldlabs):
        f=raw(10+meet.index(j));alias[raw(5+i)]=alias.get(f,f)
    ids=[j for j in range(27)if j not in alias]
    assert len(alias)==7 and len(ids)==20
    def push(v):
        return [v[i]+sum((v[j]for j,k in alias.items()if k==i),I(0))for i in ids]
    M=[push(pad(A[i],27))for i in ids];b=push([I(0)]*9+w[::-1]);c=[clock[i]for i in ids]
    assert all(u.l==u.u==0 for i,r in enumerate(M)for u in r[i:])
    for j in range(20):
        for i in range(j):
            if (c[i]-c[j]).sign():continue
            assert any((a-b).sign()for a,b in zip(M[i],M[j],strict=True)),(i,j)
    coeff=[u**5 for u in c]
    g=dot(b,[dot(r,coeff)*u**4 for r,u in zip(M,c,strict=True)])-F(1,66)
    print("raw physical withheld enclosure",g,flush=True)
    assert g.sign()
    print('literal 27→20 moving two-fold, strict on all guarded labels and theta')
    print('actual order-11 four-leaves + six-bush defect:',g)
    print('PASS: physical moving-plane rank-two anchor, no order11 claim')
if __name__=='__main__':run()
