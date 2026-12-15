#!/usr/bin/env python3
"""Old first, non-old second, and old terminal in the no-paid-kernel chart."""

from pathlib import Path
from runpy import run_path
assert __debug__
ap=run_path(str(Path(__file__).resolve().parent/"sdirk16-nonsparse-affine-old-pair.py"))
p=ap["p"]
Ball,one,zero,cover,RT,peval,margin,K0,C0,sep,hull,add,scale,mul,M,mu=(p[k]for k in
    ("Ball","one","zero","cover","RT","peval","margin","K","C","sep","hull","add","scale","mul","M","mu"))
old_data=ap["old_data"]
R0,R1,R2,VT,J,det=(p["prior"][k]for k in ("R0","R1","R2","VT","JN","det"))
DS=ap["quotient"]
def corr(old,K,R):
    return add(*(scale(Q,peval(R,r)/(sep(peval(K,r))*sep(peval(Q,r))))
                 for Q,r in zip((hull([v for j,v in enumerate(old)if j!=i])
                                 for i in range(3)),old)))
def sb(A,B):return add(A,scale(B,-1))
def last_cuts(old,K,C,gamma,yi,ti,z,u):
    y,T,d=(old[i]for i in (yi,ti,3-yi-ti))
    Hb=hull(old)
    def B(R):return peval(R,y)/sep(peval(K,y))
    Vz=peval(K,z)-u
    Zz=-(1+(z-y-2)*peval(C,z))*Vz+(z-y-2)*gamma*peval(Hb,z)
    def G2(R):
        return u*peval(corr(old,K,R),z)-peval(R,z)-B(R)*Zz
    r=RT(T);U=VT(T);bR=sep(B(r))
    RS=(R0,R1,R2)
    polD=[peval(U,y)*peval(q,d)-peval(q,y)*peval(U,d)for q in RS]
    polG=[peval(U,y)*G2(q)-peval(q,y)*G2(U)for q in RS]
    mas=(peval(polG,d),det([polD[::-1]+[zero],[zero]+polD[::-1],
                            polG[::-1]+[zero],[zero]+polG[::-1]]))
    w0=sep(G2(U))
    RH=[add(scale(q,w0),scale(U,-G2(q)))for q in RS]
    br=[B(q)for q in RH]
    GG=[add(scale(q,bR),scale(r,-b))for q,b in zip(RH,br)]
    qb=[peval(q,d)for q in GG]
    tau=-(qb[1]+T*qb[2])/sep(qb[2])
    HH=hull(old+[z,tau])
    w=M([zero]+HH)/sep(M(HH))
    f=sb(mul([-y,one],K),scale(Hb,(z-y)*Vz/sep(peval(Hb,z))))
    jF=J(f);FJ=corr(old,K,jF)
    FT=corr(old,K,r);bJ=B(jF)
    def third(xs,ii):
        for i,w in enumerate(xs):
            for v in xs[:i]:sep(w-v)
        def D(i):return sep(M(hull([v for j,v in enumerate(xs)if j!=i])))
        lam=u*D(3)
        out=[]
        for i in ii:
            w=xs[i];q=lam/D(i)
            out.append(bR*(peval(mu(f),w)+q*(w-y-peval(FJ,w)))
                       +bJ*(q*peval(FT,w)-peval(r,w)))
        return out
    fresh=third(old+[z,tau,w],[3-ti-yi,5])
    G=add(GG[0],scale(GG[1],d),scale(GG[2],d*d))
    B0=-peval(br,d)
    H=hull(old+[z])
    H0=hull([v for i,v in enumerate(old)if i!=ti]+[z])
    rr=peval(G,T)
    ratio=-u/sep(peval(K,T))
    n0,n1,n2=[M([zero]*j+H)for j in range(3)]
    r0,r1,r2=[rr*(M([zero]*j+H0)+ratio*M([zero]*j+Hb))-B0*peval(H0,T)*T**j
              for j in range(3)]
    den=sep(n0*r1-n1*r0)
    p0=(n1*r2-n2*r1)/den
    p1=(n2*r0-n0*r2)/den
    delta=p1*p1-4*p0
    if delta.hi<0:return mas,fresh,[]
    S=p["square_root"](delta)
    w,h=(-p1-S)/2,(-p1+S)/2
    return mas,fresh,third(old+[z,w,h],[4,5])

out=[[[],[],[],[]]for _ in range(3)]
def frame(old,K,C,yi,ti,kind):
    y,T,d=(old[i]for i in (yi,ti,3-yi-ti))
    R=RT(T)
    gam=zero if kind==2 else sep(K[2]*(C[1]+one/3))
    A=add([one],mul([-y-2,one],C))
    def build(R):
        F=corr(old,K,R)
        u1=K[2]*F[2]-R[4]
        u0=K[1]*F[2]+K[2]*F[1]-R[3]+u1*sum(old)
        return F,[u0,u1]
    F,U=build(R)
    b=sep(peval(F,y))
    P=DS(sb(F,scale(A,b)),[-y,one])
    B=sb(U,scale([-y-2,one],gam*b))
    if kind==2:
        FJ,UJ=build(J(hull(old)))
        v=peval(FJ,y)
        Q=DS(sb(FJ,scale(A,v)),[-y,one])
        D=add(UJ,[one])
    else:
        FJ,UJ=build(J([zero]+K))
        v=peval(FJ,y)-y
        Q=DS(add(FJ,[zero,-one],scale(C,y),scale(A,-v)),[-y,one])
        D=add(UJ,[y*gam],scale([-y-2,one],-v*gam))
    proj=sb(mul(P,D),mul(Q,B))
    assert len(proj)==3
    zz=cover(proj,105)
    assert len(zz)==2
    for z in zz:
        u0,u1=peval(P,z),peval(Q,z)
        assert margin(u0) or margin(u1)
        V=peval(hull([v for i,v in enumerate(old)if i!=yi]),z)*(peval(B,z)/u0 if margin(u0)>margin(u1) else peval(D,z)/u1)
        u=peval(K,z)-V
        for v in old:sep(z-v)
        sep(u)
        ma,fr,ol=last_cuts(old,K,C,gam,yi,ti,z,u)
        for a,v in zip(out[kind],([ma[0]],[ma[1]],fr,ol)):a.extend(v)
    return len(zz)
def run():
    counts=[[],[],[]]
    for a in cover([Ball.fromval(j)for j in (-6,18,-9,1)],114):
        kk=sep(peval(K0,a));old=[one,a,4*one-a]
        C=[C0(zero,kk),C0(one,kk)-C0(zero,kk)]
        for ti in (0,2):counts[0].append(frame(old,K0,C,1,ti,0))
    for yi,poly in enumerate(((1,-7,4),(-6,45,-90,60,-14,1),(-9,23,-14,2))):
        for a in cover([Ball.fromval(j)for j in poly],114):
            K,C=old_data(a)
            for ti in range(3):
                if ti!=yi:counts[1].append(frame([one,a,2*a-1],K,C,yi,ti,1))
    for aa,yi in ((2,1),(3,0)):
        a=Ball.fromval(aa);K,C=old_data(a)
        for ti in range(3):
            if ti!=yi:counts[2].append(frame([one,a,2*a-1],K,C,yi,ti,2))
    assert list(map(sum,counts))==[12,40,8]
    for n,values in zip((12,40,8),out):
        assert list(map(len,values))==[n,n,2*n,2*n]
        for col,(num,den) in zip(values,((32,1),(1<<24,1),(4,1),(1,8))):
            assert min(map(margin,col))>num*Ball.unit//den
    print("Old first, non-old second, old terminal: 12+40+8 frames; "
          "120 masked endpoint and 240 unmasked third-row cuts.")
if __name__=="__main__":run()
