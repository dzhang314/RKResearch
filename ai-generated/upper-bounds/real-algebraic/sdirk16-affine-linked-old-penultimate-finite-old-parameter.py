#!/usr/bin/env python3
"""Finite old parameters in the affine linked zero-mask old-penultimate case."""
from pathlib import Path
from runpy import run_path
from itertools import permutations

assert __debug__
base=Path(__file__).resolve().parent

def symbolic_guard():
    import sympy as S
    y,z,p0,p1,p2,b0,b1,b2,u0,u1,v0,v1=S.symbols("y z p0 p1 p2 b0 b1 b2 u0 u1 v0 v1")
    p=p0+p1*y+p2*y*y
    B=b0+b1*y+b2*y*y
    Lp=p1+p2*(y+z)
    LB=b1+b2*(y+z)
    hp=y+u0+u1*z+(z-y-2)*p
    tB=v0+v1*z+(z-y-2)*B
    assert S.expand(Lp*B-LB*p-(p1*b0-b1*p0+(p2*b0-b2*p0)*(y+z)+(p2*b1-b2*p1)*y*z))==0
    compat=S.Poly(S.expand(Lp*tB-LB*hp),y,z)
    assert compat.degree(y)<=2 and compat.degree(z)<=2
    br,bv,bp,rd,vd,pd=S.symbols("br bv bp rd vd pd")
    om=br*vd-bv*rd
    en=br*pd-bp*rd
    et=bv*pd-bp*vd
    assert S.expand(om*bp-en*bv+et*br)==0
    assert S.expand(om*pd-en*vd+et*rd)==0

def replay():
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    Ball.bits=896; Ball.unit=1<<896
    P=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
    P["prepare"]()
    u=P["prepare"].__globals__
    (one,zero,peval,sep,margin,hull,RT,VT,add,mul,scale,sub,quo,cover,tighten,M,
     xap,xsc,xmul,xeval,lift,minus,pyn)=(u[k]for k in ("one","zero","peval","sep","margin","hull","RT","VT","add","mul","scale","sub","quo","cover","tighten","M",
     "xap","xsc","xmul","xeval","lift","minus","pyn"))
    ap=u["ap"]

    R0,R1,R2=(u[k] for k in ("R0","R1","R2"))
    def ep(P,T):
        s=P[-1]
        for r in P[-2::-1]:
            s=add(mul(s,T),r)
        return s
    old=([one],[zero,one],[-one,2*one])
    cuts=[]
    for ti,T in enumerate(old):
        other=[j for j in range(3) if j!=ti]
        R=[add([r0],scale(T,r1),scale(mul(T,T),r2))for r0,r1,r2 in zip(R0,R1,R2)]
        U,V=[ep(R,old[j]) for j in other]
        assert (len(U)-1,len(V)-1)==((4,4),(2,6),(2,6))[ti]
        sep(U[-1])
        aa=cover(U,100)
        assert len(aa)==(4,2,2)[ti]
        for box in aa:
            a=tighten(U,box)
            assert a is not None
            cuts.append(peval(V,a))
    assert len(cuts)==8 and min(map(margin,cuts))>13*Ball.unit
    print("Affine zero-mask terminal B guard: 4+2+2 old boxes, opposite old evaluations >13.")

    a=zero
    old=(one,a,2*a-one)
    K,C=ap["old_data"](a)
    gamma=sep(K[2]*(C[1]+one/3))
    Q=hull(old)
    J=lambda P:[zero]+[v/(j+1)for j,v in enumerate(P)]
    f=sub(J(K),K)
    q=[M([zero]*j+Q) for j in range(4)]
    Om=u["omega_polynomial"](q,lambda a,b:a*b,lambda a,b:a-b)
    CyOy=mul(C,Om)
    Y=[zero,one]; Z=pyn(0,1)
    def model(R):
        FR=add(*(scale(Qi,peval(R,i)/(sep(peval(Qi,i))*sep(peval(K,i))))
                  for j,i in enumerate(old) for Qi in (hull(old[:j]+old[j+1:]),)))
        Ur=scale(quo(sub(mul(K,FR),R),Q),one/gamma)
        Br=sub(mul(C,Ur),FR)
        return FR,Ur,Br
    def linq(P,root):
        R=P[:]
        A=[None]*(len(R)-1)
        for j in range(len(A)-1,-1,-1):
            A[j]=R[j+1]
            R[j]=add(R[j],mul(root,A[j]))
        assert all(v.contains0()for v in R[0])
        return A
    def trim(P,d):
        assert all(v.contains0() for v in P[d+1:])
        return P[:d+1]
    def xt(P,d):
        return [trim(x,d)for x in P]
    def resZ(P,Q):
        return ap["polynomial_det"](ap["sylvester"](P,Q))

    def resY(P,Q):
        return u["numeric_det"]([[c[0]for c in row]for row in ap["sylvester"](lift(P),lift(Q))])

    Fx,Ux,Bx=model(J([zero]+K))
    p=add(Bx,Y)
    nu=[[-2*one,-one],[one]]
    LX=[p[1:],[p[2]]]
    HX=xap(xap([[zero,one]],lift(Ux)),xmul(nu,[p]))
    assert len(HX)==2
    N=xap(xsc(lift(K),CyOy),xsc(lift(Om),f))
    D=xt(linq(minus(xsc(lift(f),CyOy),xsc(lift(mul(C,Om)),f)),Y),2)
    generic=[]; exceptional=[]
    for it,ip,id in permutations(range(3)):
        T,tau,d=(old[i]for i in (it,ip,id))
        R,V,RP=RT(T),VT(T),RT(tau)
        FR,UR,BR=model(R); FV,UV,BV=model(V); FP,UP,BP=model(RP)
        LR=[BR[1:],[BR[2]]]
        TR=xap(lift(UR),xmul(nu,[BR]))
        Ccore=xt(minus(xmul(LX,TR),xmul(HX,LR)),2)
        ER=xt(xap(xmul(LR,N),xmul(TR,D)),5)
        Rd,Vd,Pd=(peval(x,d)for x in (R,V,RP))
        omega=sub(scale(BR,Vd),scale(BV,Rd))
        eta0=sub(scale(BR,Pd),scale(BP,Rd))
        zeta=sub(scale(BV,Pd),scale(BP,Vd))
        G=xap(xsc(lift(RP),omega),xsc(lift(V),scale(eta0,-one)),xsc(lift(R),zeta))
        FG=xap(xsc(lift(FP),omega),xsc(lift(FV),scale(eta0,-one)),xsc(lift(FR),zeta))
        Pg=xap(xsc(linq(G,[d]),CyOy),xsc(xmul(lift(Om),linq(FG,[d])),f))
        Q2=xt(linq(Pg,Y),4)
        E0=resZ(Q2,ER); E1=resZ(Q2,Ccore)
        E0,E1=trim(E0,22),trim(E1,12)
        assert len(E0)==23 and len(E1)==13 and len(Q2)==3 and len(ER)==4 and len(Ccore)==3
        sep(E0[-1]);sep(E1[-1])

        assert len(omega)==len(eta0)==3
        generic.append(resY(E0,E1))
        exceptional.append(resY(omega,eta0))
    assert len(generic)==len(exceptional)==6
    assert min(map(margin,generic))>(1<<2900)*Ball.unit
    assert min(map(margin,exceptional))>(1<<63)*Ball.unit
    print("Affine zero-mask old-penultimate: six padded (22,12) finite-parameter norms >2^2900.")
    print("Common-zero pivot: six padded (2,2) finite-parameter norms >2^63.")


if __name__=='__main__':
    symbolic_guard()
    replay()
