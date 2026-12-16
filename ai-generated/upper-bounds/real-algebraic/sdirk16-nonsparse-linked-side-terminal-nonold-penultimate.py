#!/usr/bin/env python3
"""Complementary linked side terminal, non-old penultimate, no masks."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent

def algebra_guard():
    import sympy as S
    a,y,z,d0,d1,d2,T,L=S.symbols("a y z d0 d1 d2 T L")
    b=4-a
    s=(a*b-2)/2
    H=lambda x: (5-x)*s-2*(x-1)
    rho=lambda x: (x-5)*(x-b)/2
    D=d2-(a+y)*d1+a*y*d0
    E=H(y)*d0+rho(y)*(d1-a*d0)
    Estar=(5-y)*(-d2/2+2*d1-d0)-2*(y-1)*d0
    psi=-H(y)*(z-b)/2-s*rho(y)
    A2=H(z)*Estar-4*(z-b)*D
    B3=(y-1)*(z-b)*D+s*(z-y)*Estar
    C=H(z)*T-3*s*(z-y)*L
    assert S.expand(E-(5-y)*D/2-Estar)==0
    assert S.expand(B3-D*psi-s*(z-y)*E)==0
    assert S.expand(C*B3-D*H(y)*(z-1)*(z-b)*T-s*(z-y)*(T*A2-3*L*B3))==0

def run():
    provider=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
    provider["prepare"]()
    u=provider["prepare"].__globals__
    (Ball,one,zero,peval,sep,margin,cover,hull,add,mul,scale,sub,quo,at,lift,R0,R1,R2,
     project,interpolate,linear_lift,tighten,taylor,third_cuts,pyn,xeval,b_and_u,
     xap,xsc,xmul,minus)=(u[k] for k in (
         "Ball","one","zero","peval","sep","margin","cover","hull","add","mul","scale","sub",
         "quo","at","lift","R0","R1","R2","linked_projectors","interpolate","linear_lift",
         "tighten","taylor","third_cuts","pyn","xeval","b_and_u","xap","xsc","xmul","minus"))
    u["u"]["omega_guard"]()
    algebra_guard()

    a,b=[2*one,one],[2*one,-one]
    s=sub(scale(mul(a,b),one/2),[one])
    R=[add([c],scale(a,d),scale(mul(a,a),e)) for c,d,e in zip(R0,R1,R2)]
    # Only the terminal row and its calibration are used; the other
    # two model inputs to the shared projector do not enter that row.
    F,_,Hb,T0,delta,cal=project(R,R,R,[one])
    Y,y,z=pyn(0,1),pyn(1,1),pyn(1,Fraction(3,2))
    nu,diff=pyn(-2,Fraction(1,2)),pyn(0,Fraction(1,2))
    bz=minus(z,[b])
    HC=[add(scale(s,5),[2*one]),add(scale(s,-1),[-2*one])]
    Hz=xeval(HC,z)
    Q2=[b,scale(add(b,[one]),-1),[one]]
    B,U=b_and_u(R)
    L=xap([B[1]],xsc(xap(y,z),B[2]))
    T=xap(xsc(xeval(U,z),[3*one]),xmul(nu,xeval(B,y)))

    def Delta(P):
        J=[[zero]]+[scale(c,one/(i+1)) for i,c in enumerate(P)]
        return u["ap"]["xm"](xmul([scale(a,-1),[one]],minus(J,P)),0)
    d0,d1,d2=[Delta([[zero]]*i+Q2) for i in range(3)]
    D=minus([sub(d2,mul(a,d1))],xsc(y,sub(d1,mul(a,d0))))
    kdelta=add(scale(d2,-one/2),scale(d1,2),scale(d0,-1))
    E=minus(xsc(minus(pyn(5),y),kdelta),xsc(Y,scale(d0,2)))
    A2=minus(xmul(Hz,E),xsc(xmul(bz,D),[4*one]))
    B3=xap(xmul(xmul(Y,bz),D),xsc(xmul(diff,E),s))
    G=minus(xmul(T,A2),xsc(xmul(L,B3),[3*one]))
    assert len(F)==8 and len(G)==6
    assert max(map(len,F))<=9 and max(map(len,G))<=7
    projection=interpolate(u["ap"]["sylvester"](F,G),82)
    assert len(projection)==83 and margin(projection[-1])
    S=quo(quo(projection,Hb),T0)
    S=quo(quo(S[::-1],delta[::-1]),delta[::-1])[::-1]
    assert len(S)==74

    def local(P,I):
        m=(I.lo+I.hi)//2
        return peval(taylor(P,Ball(m)),Ball(I.lo-m,I.hi-m))

    factors=(Hb,T0,delta)
    for factor,num in zip(factors,(3,2,2)):
        assert len(factor)==num+1
        if num==3:
            values=[peval(factor,(v-2)*one) for v in (-3,-2,1,2,3,4)]
            assert all((x*y).hi<0 for x,y in zip(values[::2],values[1::2]))
        else:
            assert (factor[1]*factor[1]-4*factor[0]*factor[2]).lo>0
        roots=cover(factor,90)
        assert len(roots)==num
        derivative=[j*v for j,v in enumerate(factor) if j]
        for x in roots:
            x=tighten(factor,x)
            assert x is not None
            sep(local(S,x))
            sep(local(derivative,x))
            sep(peval(s,x))
            sep(x+1)
            for other in factors:
                if other is not factor:
                    sep(local(other,x))
            if factor is delta:
                sep(local(B[1],x))
                sep(local(F[-2],x))

    aa=cover(S,28)
    assert len(aa)==35
    quotient_cuts,third_pairs=[],[]
    for x in aa:
        x=tighten(S,x)
        assert x is not None
        f,g=at(F,x),at(G,x)
        yy=linear_lift(f,g)
        if yy is None:
            P=f if margin(f[-1]) else g
            yy=[tighten(P,v) for v in cover(P,29)]
        yy=[v for v in yy if v is not None and not margin(peval(f,v)) and not margin(peval(g,v))]
        assert len(yy)==1
        Y0=yy[0]
        a0,b0=x+2,2-x
        y0,z0=Y0+1,1+3*Y0/2
        Q=hull([one,a0,b0])
        hy,oy,oz,fy,N,BT=[peval(at(W,x),Y0) for W in cal[:6]]
        left=third_cuts(a0,b0,y0,z0,Q,hy,oy,oz,fy,N,BT,terminal=a0,other_old=one)[0]
        right=third_cuts(a0,b0,y0,z0,Q,hy,oy,oz,fy,N,BT,terminal=a0,other_old=b0)[0]
        if margin(left) and margin(right):
            third_pairs.append(min(margin(left),margin(right)))
        else:
            D0,E0,L0,T1=[peval(at(W,x),Y0) for W in (D,E,L,T)]
            cut=E0*hy*oy*(z0-a0)*(z0-one)*T1-N*D0*(4*T1+3*Y0*L0)
            quotient_cuts.append(cut)
    assert (len(third_pairs),len(quotient_cuts))==(27,8)
    assert min(third_pairs)>Ball.unit//32
    assert min(map(margin,quotient_cuts))>12*Ball.unit
    print("Linked side terminal / non-old tau, zero masks: 5 old-first and 2 reciprocal-only fibers.")
    print("35 lifts: 27+27 actual old third cuts and 8 exact second-row quotient cuts.")

if __name__=="__main__":
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896
        Ball.unit=1<<Ball.bits
        run()
    finally:
        Ball.bits,Ball.unit=saved
