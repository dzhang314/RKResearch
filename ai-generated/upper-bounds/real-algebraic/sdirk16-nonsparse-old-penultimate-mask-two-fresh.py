#!/usr/bin/env python3
"""Old penultimate mask, old terminal, and two non-old first rows."""


from pathlib import Path
from runpy import run_path
assert __debug__
base=Path(__file__).resolve().parent
f=run_path(str(base/"sdirk16-nonsparse-old-terminal-off-mask.py"))
p,ap=f["p"],f["ap"]
Ball,one,zero,sep,margin,peval,hull,RT,M,mu,add,mul,scale,cover=(
 p[k]for k in ("Ball","one","zero","sep","margin","peval","hull","RT","M","mu","add","mul","scale","cover"))
R0,R1,R2,ev=(f[k]for k in ("R0","R1","R2","ev"))
CN,K0=p["C"],p["K"]
def sub(a,b):return add(a,scale(b,-1))
def old_data(a,affine):
    if affine:return ap["old_data"](a)
    s=sep(peval(K0,a));c=CN(zero,s)
    return K0,[c,CN(one,s)-c]
def frames(affine,t,d):
    O=[[one],[zero,one],[-one,2*one]if affine else[4*one,-one]]
    A,D=O[t],O[d]
    aa=add(ev(R0,D),mul(A,ev(R1,D)),mul(mul(A,A),ev(R2,D)))
    for a in cover(aa,120):
        yield [peval(o,a)for o in O]
def fit(old,R,K,C):
    Q=hull(old);Q1=[hull([z for j,z in enumerate(old)if i!=j])for i in range(3)]
    F=add(*(scale(q,peval(R,x)/(sep(peval(K,x))*sep(peval(q,x))))for q,x in zip(Q1,old)))
    u1=K[2]*F[2]-R[4]
    u0=K[1]*F[2]+K[2]*F[1]-R[3]+u1*sum(old)
    gamma=sep(K[2]*(C[1]+one/3))
    B=sub(scale(mul(C,[u0,u1]),one/gamma),F)
    return F,B,[u0,u1],gamma
def om(Q):
    m=[M([zero]*i+Q)for i in range(4)]
    q0,q1,q2,q3=m
    # Omega(t)=(q2-t*q1)^2-(q1-t*q0)*(q3-t*q2), ascending.
    m0,m1,m2=[q1,-q0],[q2,-q1],[q3,-q2]
    return sub(mul(m1,m1),mul(m0,m2))

def cuts(old,t,j,affine):
    a=old[1];T=old[t];d=old[3-t-j]
    K,C=old_data(a,affine)
    RT0=RT(T)
    Q=hull(old)
    F,B,_,gamma=fit(old,RT0,K,C)
    ys=cover(B,114)
    assert len(ys)==2
    oo=om(Q);mm=mu(K)
    RQ=[zero]+[q/(i+1)for i,q in enumerate(Q)]
    FQ,BQ,UQ,_=fit(old,RQ,K,C)
    vals=[]
    for y in ys:
        for o in old:sep(y-o)
        Cy=sep(peval(C,y))
        uy=-sep(peval(mm,y))/Cy
        beta=gamma*peval(BQ,y)+Cy
        P=sub(scale(mul(oo,F),uy),scale(RT0,peval(oo,y)))
        pp=ap["quotient"](ap["quotient"](P,[-y,one]),[-d,one])
        assert len(pp)==3
        for z in cover(pp,110):
            for o in old+[y]:sep(z-o)
            Cz=peval(C,z)
            Oy,Oz=peval(oo,y),peval(oo,z)
            Vzh=peval(K,z)*Oy-uy*Oz
            Az=one+(z-y-2)*Cz
            first=gamma*(one+Cy+peval(UQ,z))+beta*(z-y-2)*gamma
            second=gamma*peval(FQ,z)+Cy*Cz+beta*Az
            vals.append(peval(Q,z)*Oy*first-Vzh*second)
    return vals

def run():
    for aff in (False,True):
        rr=0;out=[]
        for t in range(3):
            for j in range(3):
                if j==t:continue
                d=3-t-j
                for old in frames(aff,t,d):
                    rr+=1
                    out.extend(cuts(old,t,j,aff))
        assert (rr,len(out))==((24,96) if aff else (20,72))
        assert min(map(margin,out))>(Ball.unit//16384 if aff else Ball.unit//1024)
        print("Old penultimate mask, affine" if aff else "Old penultimate mask, complementary",
              ":",rr,"old frames,",len(out),"second-row primitive cuts.")
    # With g_b=0, the same zero kernel coefficient forces R_T(b)=0.
    vals=[]
    for a in cover([Ball.fromval(v)for v in (-17,39,-24,4)],115):
        b=2*a-1
        vals.extend(peval(RT(t),b)for t in (one,a,b))
    assert len(vals)==9 and min(map(margin,vals))>16*Ball.unit
    print("Affine old penultimate mask, zero third old defect: nine terminal evaluation cuts.")

if __name__=="__main__":run()
