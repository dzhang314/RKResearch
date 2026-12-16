#!/usr/bin/env python3
"""Exact regular affine linked common-zero exclusion, all old terminal labels."""
from pathlib import Path
from runpy import run_path
from math import isqrt

assert __debug__
base = Path(__file__).resolve().parent

def symbolic_guard():
    from sympy import QQ
    from sympy.polys.fields import field
    from sympy.polys.rings import ring
    F,a=field("a",QQ); P,X=ring("X",F); G=P.ground_new
    D=a**3-7*a*a+10*a-2
    s2=a*a-4*a+2
    E=4*a**3-24*a*a+39*a-17
    H=(a-3)*(a-2)**2*(a-1)**3
    b=2*a-1
    old=(F.one,a,b)
    Q=(X-1)*(X-G(a))*(X-G(b))
    K=-X*X/2+2*X-1-(X-1)*(X-G(a))*G((3*a-5)/D)
    k1,k2=K[(1,)],K[(2,)]
    s=K.evaluate(X,a)
    C=1+G(k1)+(1+(X-1)/G(2*s))*G(2*k2/3-1)+X*G(2*k2/3)
    gamma=k2*(C[(1,)]+F.one/3)
    assert s==-s2/2 and K.evaluate(X,b)==-s2*E/(2*D)
    assert gamma==H/(3*s2*D*D)
    J=lambda f:P.from_dict({(i+1,):c/(i+1) for (i,),c in f.items()})
    assert J(K)+(C-1)*K==G(gamma)*Q
    cols=[]
    for i in old:
        Qi=Q.exquo(X-G(i))
        cols.append(Qi/G(Qi.evaluate(X,i)*K.evaluate(X,i)))
    def model(r):
        I=sum(Fi*G(r.evaluate(X,i)) for Fi,i in zip(cols,old))
        U=(K*I-r).exquo(Q)/G(gamma)
        return U,C*U-I
    vb=((a-3)**2*(a*a-6*a+7),(a-3)*(a-2)*(a*a-5*a+5),2*(a-3)*(a-2)**2*(a-1),
        6*(a-2)**2*(a-1)**2,24*(a-1)**4)
    for j,v in enumerate(vb):
        U,B=model(X**j)
        L=B.get((1,),F.zero)+2*(a+1)*B.get((2,),F.zero)
        assert H*L==D*v
    U,B=model(J(X*K))
    p=X+B
    assert p[(2,)]==(3*a-5)/(4*E)
    assert p[(1,)]==-2*(a+1)*p[(2,)]
    z=G(2*(a+1))-X
    Uz=sum(G(c)*z**i for (i,),c in U.items())
    HH=X+Uz+(z-X-2)*p
    qy=G(5-3*a)*X**2+G(12*a*a-26*a+10)*X+G(-8*a**3+12*a*a+11*a-15)
    assert G(2*E)*HH==(X+G(a-4))*qy

def replay():
    P=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
    P["prepare"]()
    u=P["prepare"].__globals__
    (Ball,one,zero,peval,sep,margin,hull,RT,add,mul,scale,sub,quo,cover,tighten,R0,R1,R2)=(
        u[k] for k in ("Ball","one","zero","peval","sep","margin","hull","RT","add","mul",
                       "scale","sub","quo","cover","tighten","R0","R1","R2"))
    A=[zero,one]
    a1=[-one,one]; a2=[-2*one,one]; a3=[-3*one,one]
    v=[mul(mul(a3,a3),[7*one,-6*one,one]),
       mul(mul(a3,a2),[5*one,-5*one,one]),
       scale(mul(mul(a3,a1),mul(a2,a2)),2),
       scale(mul(mul(a2,a2),mul(a1,a1)),6),
       scale(mul(mul(a1,a1),mul(a1,a1)),24)]
    all_cuts=[]
    for T,degree,count in (([one],4,2),(A,6,4),([-one,2*one],6,4)):
        tsq=mul(T,T)
        coeffs=[add([r0],scale(T,r1),scale(tsq,r2)) for r0,r1,r2 in zip(R0,R1,R2)]
        P0=add(*(mul(co,vi) for co,vi in zip(coeffs,v)))
        assert len(P0)==degree+1
        sep(P0[-1])
        aa=cover(P0,90)
        assert len(aa)==count
        for ai in aa:
            a=tighten(P0,ai)
            assert a is not None
            sep(a-one);sep(a-2);sep(a-3);sep(3*a-5)
            b=2*a-one
            olds=(one,a,b)
            K,C=u["ap"]["old_data"](a)  # guards D and K(a)
            gamma=sep(K[2]*(C[1]+one/3))
            Q=hull(olds)
            R=RT(peval(T,a))
            F=add(*(scale(Qi,peval(R,i)/(sep(peval(Qi,i))*sep(peval(K,i))))
                    for oi,i in enumerate(olds) for Qi in (hull(olds[:oi]+olds[oi+1:]),)))
            U=scale(quo(sub(mul(K,F),R),Q),one/gamma)
            B=sub(mul(C,U),F)
            assert (B[1]+2*(a+1)*B[2]).contains0()
            c2=sep(5-3*a)
            c1=12*a*a-26*a+10
            c0=-8*a**3+12*a*a+11*a-15
            disc=c1*c1-4*c2*c0
            assert disc.lo>0
            r=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
            for y in (4-a,(-c1+r)/(2*c2),(-c1-r)/(2*c2)):
                z=2*(a+1)-y
                all_cuts.append(peval(U,z)+(z-y-2)*peval(B,y))
    assert len(all_cuts)==30
    assert 4*min(map(margin,all_cuts))>5*Ball.unit
    print("Affine linked common-zero guard: degrees 4/6/6, 2+4+4 real boxes, 30 terminal-row cuts >5/4.")


if __name__=="__main__":
    symbolic_guard()
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896
        Ball.unit=1<<896
        replay()
    finally:
        Ball.bits,Ball.unit=saved
