#!/usr/bin/env python3
"""Exact cover, then all 15 earlier/mixed marker pair incompatibilities."""
from fractions import Fraction as F
from pathlib import Path
import json,sys
from setup import checked,key44,key123
from early_extra import CV,DK,Geometry
assert sys.argv[1:] in (["fast"],["direct"])
mode=sys.argv[1]; direct=mode=="direct"
here=Path(__file__).resolve().parent
T=checked(key44,mode)
G=T["G"]; M=checked(key123,mode)
E=Geometry(G,M,mode);nz=E.nz;val=E.val;zero=E.zero;one=E.one
C=json.loads((here/"early_disks.json").read_text())
fixed=[a for a,_ in T["groups"]]
assert len(C)==len(fixed)==6
A=[]
rows0=((18,18,24,92),(24,24,60,64),(60,60,56,104),
       (70,70,4,60),(40,40,52,72),(38,38,28,84))
for j,(a,cert,prior4) in enumerate(zip(fixed,C,T["data"],strict=True),1):
    bank=[]; count=[0,0,0]
    assert len(cert)==3
    for mi,(xd,cs) in enumerate(cert):
        xs=DK.validate(G,mode,E.initial(a,mi),xd)
        rows=[]
        for x,(ud,cu) in zip(xs,cs,strict=True):
            count[0]+=1
            b=E.fourth(a,mi,x)
            us=DK.validate(G,mode,b['q4'],ud)
            for u,(vd,cv) in zip(us,cu,strict=True):
                count[1]+=1
                d=E.fifth(b,u)
                vs=DK.validate(G,mode,d['q5'],vd)
                for v,wd in zip(vs,cv,strict=True):
                    count[2]+=1
                    old,Q6=E.sixth(d,v)
                    zs=DK.validate(G,mode,Q6,wd)
                    rows.append((tuple(b['t']*r for r in old),tuple(b['t']*w for w in zs)))
        bank.append(rows)
    bank.append([(CV.reflect_heads(b,u,False),tuple(b['t']*w for w in zs)) for b,u,zs in prior4])
    assert tuple(map(len,bank))==rows0[j-1]
    A.append(bank)
    print(f"Embedding {j}: complete {count[0]}/{count[1]}/{count[2]} new fourth/fifth/sixth covers; prospective tuples {rows0[j-1]} by marker.",flush=True)

if direct:
    B=1<<512
    def dr(q):
        l,r=q.a,q.b
        return (l.numerator*B)//l.denominator,-((-r.numerator*B)//r.denominator)
    def away(A,U):
        lo=hi=0
        for (l,r),(p,q) in zip(A,U,strict=True):
            z=(l*p,l*q,r*p,r*q)
            lo+=min(z);hi+=max(z)
        return lo>0 or hi<0
else:
    def dr(q):return q
    def away(A,U):return nz(sum(x*y for x,y in zip(A,U,strict=True)))
leg=(-1,56,-756,4200,-11550,16632,-12012,3432)
def work(j):
    a0=fixed[j]
    missing=[a for k,a in enumerate(fixed) if k!=j]
    rhs=[-56*r*(1-r)*(r-a0)**3*E.at(leg,r) for r in missing]
    def row(pair,inverse):
        heads,zs=pair
        if inverse:heads=tuple(one-h for h in heads); zs=tuple(one-z for z in zs)
        den=[]
        for r in missing:
            t=one
            for z in heads:
                assert nz(r-z)
                t=t*(r-z)
            den.append(one/t)
        fs=[]
        for x in zs:
            R=[]
            for k,(r,c,s) in enumerate(zip(missing,rhs,den,strict=True)):
                t=c*s
                for h,f in enumerate(missing):
                    if h!=k:
                        assert nz(r-f)
                        t=t*(x-f)/(r-f)
                R.append(dr(t))
            fs.append(R)
        return list(map(dr,den)),fs
    fwd=[[row(p,False) for p in L] for L in A[j]]
    rev=[[row(p,True) for p in L] for L in A[-j-1]]
    n=0
    for i,fw in enumerate(fwd):
        for k,bw in enumerate(rev):
            if i==k==3:continue
            for m_f,vf in fw:
                for m_r,vr in bw:
                    assert all(away(x,m_r) for x in vf) or all(away(x,m_f) for x in vr),(j,i,k,n)
                    n+=1
    return n
totals=[]
for i in range(6):
    n=work(i);totals.append(n)
    print(f"Original embedding {i+1}: all {n} opposite pairs outside 4+4 ruled out by the paid actual sixth contact and fixed missing quartic.",flush=True)
assert totals==[20848,30480,50880,50880,30480,20848] and sum(totals)==204416
print("All 204416 genuine necessary opposite prefix pairs excluded in this mixed-marker dispatch; no wider bound asserted.",flush=True)
