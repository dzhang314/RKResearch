#!/usr/bin/env python3
"""Complementary linked side terminal, other side old penultimate, no masks."""
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent

def run():
    p=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
    p["prepare"]()
    u=p["prepare"].__globals__
    (Ball,one,zero,peval,sep,margin,cover,hull,RT,VT,add,mul,scale,sub,quo,at,
     lift,fsharp,R0,R1,R2,project,interpolate,linear_lift,tighten,taylor,third_cuts)=(
         u[k] for k in ("Ball","one","zero","peval","sep","margin","cover","hull","RT","VT",
                        "add","mul","scale","sub","quo","at","lift","fsharp","R0","R1","R2",
                        "linked_projectors","interpolate","linear_lift","tighten","taylor","third_cuts"))
    u["u"]["omega_guard"]()
    a=[2*one,one]
    R=[add([r],scale(a,v),scale(mul(a,a),w)) for r,v,w in zip(R0,R1,R2)]
    V0=VT(zero)
    V1=sub(VT(one),V0)
    V=[add([v],scale(a,t)) for v,t in zip(V0,V1)]
    Rd=add(R1,scale(R2,4))
    F,G,_,T0,delta,cal=project(R,lift(Rd),V,[one])
    assert len(F)==8 and len(G)==6
    assert max(map(len,F))<=9 and max(map(len,G))<=6
    P=interpolate(u["ap"]["sylvester"](F,G),75)
    assert len(P)==76 and margin(P[-1])
    S=quo(quo(quo(P,T0),delta),delta)
    assert len(S)==70

    def local_eval(F,I):
        m=(I.lo+I.hi)//2
        return peval(taylor(F,Ball(m)),Ball(I.lo-m,I.hi-m))

    for factor,kind in ((T0,"zero"),(delta,"infinity")):
        assert len(factor)==3 and (factor[1]*factor[1]-4*factor[0]*factor[2]).lo>0
        boxes=cover(factor,90)
        assert len(boxes)==2
        for A in boxes:
            A=tighten(factor,A)
            assert A is not None
            a=A+2
            sep(a-1)
            sep(a*(4-a)-2)
            sep(local_eval(S,A))
            if kind=="zero":
                sep(local_eval(delta,A))
            else:
                sep(local_eval(T0,A))
                sep(local_eval(F[-2],A))
                R0a=RT(a)
                assert all(not c.contains0() for c in (
                   u["bmodel"](lift(R0a))[1][0],))

    aa=cover(S,27)
    assert len(aa)==31
    early, old_third, fresh_third=[],[],[]
    for A in aa:
        A=tighten(S,A)
        assert A is not None
        f,g=at(F,A),at(G,A)
        yy=linear_lift(f,g)
        if yy is None:
            C=f if margin(f[-1]) else g
            yy=[tighten(C,y) for y in cover(C,28)]
        yy=[y for y in yy if y is not None and not margin(peval(f,y)) and not margin(peval(g,y))]
        assert len(yy)==1
        Y=yy[0]
        a,b=A+2,2-A
        y,z=Y+1,1+3*Y/2
        Q=hull([one,a,b])
        hy,oy,oz,fy,N,BT,omega,eta,zeta=[peval(at(F,A),Y) for F in cal]
        M=add(scale(Rd,omega),scale(VT(a),-eta),scale(RT(a),zeta))
        Mg,Mf=quo(M,[-one,one]),quo(fsharp(M,a,b),[-one,one])
        qcut=hy*oy*peval(Mg,z)+3*fy*oz*peval(Mf,z)
        if margin(qcut):
            early.append(qcut)
        else:
            cb,cw=third_cuts(a,b,y,z,Q,hy,oy,oz,fy,N,BT,terminal=a,other_old=one)
            old_third.append(cb)
            fresh_third.append(cw)
    assert (len(early),len(old_third),len(fresh_third))==(2,29,29)
    assert min(map(margin,early))>(1<<20)*Ball.unit
    assert min(map(margin,old_third))>Ball.unit//8
    assert min(map(margin,fresh_third))>Ball.unit//(1<<20)
    print("Linked side terminal / other side old tau, zero masks: 2 old-first and 2 infinity fibers.")
    print("31 lifts: 2 actual second-row quotients and 29 old + 29 non-old third-row cuts.")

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
