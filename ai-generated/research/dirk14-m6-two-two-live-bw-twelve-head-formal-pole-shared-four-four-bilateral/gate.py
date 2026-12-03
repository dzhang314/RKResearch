#!/usr/bin/env python3
"""Exhaustive real opposite-bank matching against the true sixth contacts."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json,sys
from cover import load,early,next_exterior,reflect_heads
from disks import validate
assert sys.argv[1:] in (["fast"],["direct"])
mode=sys.argv[1]; direct=mode=="direct"
root=Path(__file__).resolve().parent
G=load(mode)
ps=G["D"]["D"]
assert [(-1)**k*sum(ps[j]*comb(j,k) for j in range(k,len(ps)))
        for k in range(len(ps))]==list(ps)
nz=G["nz"]; val=G["val"]; at=G["at"]
zero,one=val(0),val(1)
groups=early(G,mode)
C=json.loads((root/"disks.json").read_text())
assert len(C)==len(groups)==6

data=[]
for j,((a,records),cert) in enumerate(zip(groups,C,strict=True),1):
    items=[]
    assert len(records)==len(cert)
    for b,pair in zip(records,cert,strict=True):
        assert (b["ix"],b["sign"])==(pair["ix"],pair["sign"])
        us=validate(G,mode,b["Q5"],pair["five"])
        for u,p in zip(us,pair["six"],strict=True):
            Q6=next_exterior(b,u)
            zs=validate(G,mode,Q6,p)
            items.append((b,u,zs))
    print(f"Embedding {j}: all {len(records)} fifth and {len(items)} sixth sextics covered in full, with actual denominator and silent-zero guards.",flush=True)
    data.append(items)
assert [len(s) for s in data]==[92,64,104,60,72,84]

if direct:
    B=1<<512
    def dr(q):
        l,r=q.a,q.b
        return (l.numerator*B)//l.denominator, -((-r.numerator*B)//r.denominator)
    def away(A,U):
        lo=hi=0
        for (l,r),(p,q) in zip(A,U,strict=True):
            z=(l*p,l*q,r*p,r*q)
            lo+=min(z);hi+=max(z)
        return lo>0 or hi<0
else:
    def dr(q):return q
    def away(A,U):
        return nz(sum(x*y for x,y in zip(A,U,strict=True)))
leg=(-1,56,-756,4200,-11550,16632,-12012,3432)
for j,(a,_) in enumerate(groups):
    a0=a
    missing=[b for k,(b,_) in enumerate(groups) if j!=k]
    rhs=[-56*r*(1-r)*(r-a0)**3*at(leg,r) for r in missing]
    def row(b,u,zs,inverse):
        heads=reflect_heads(b,u,inverse)
        den=[]
        for r in missing:
            t=one
            for z in heads:
                assert nz(r-z)
                t=t*(r-z)
            den.append(one/t)
        fs=[]
        for z in zs:
            x=b["t"]*z
            if inverse:x=one-x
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
    fwd=[row(b,u,z,False) for b,u,z in data[j]]
    rev=[row(b,u,z,True) for b,u,z in data[-j-1]]
    nf=nr=0
    for m_f,vf in fwd:
        for m_r,vr in rev:
            if all(away(x,m_r) for x in vf):
                nf+=1
            elif all(away(x,m_f) for x in vr):
                nr+=1
            else:
                raise AssertionError((j,nf,nr))
    assert nf+nr==len(fwd)*len(rev)
    print(f"Original embedding {j+1}: all {nf+nr} opposite prefix pairs excluded by an actual sixth contact with the residual quartic.",flush=True)
print("Exhausted the shared proper formal 4+4 mark placement, not the other mark timings or any unrestricted width.",flush=True)
