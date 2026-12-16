#!/usr/bin/env python3
"""Complementary linked side terminal, either old penultimate, no masks."""
from pathlib import Path
from runpy import run_path
import sys

assert __debug__
base=Path(__file__).resolve().parent

def side_case(p, *, other_side):
    u=p["prepare"].__globals__
    (Ball,one,zero,peval,sep,margin,cover,hull,RT,VT,add,mul,scale,sub,quo,at,
     lift,fsharp,R0,R1,R2,project,interpolate,linear_lift,tighten,taylor,third_cuts)=(
         u[k] for k in ("Ball","one","zero","peval","sep","margin","cover","hull","RT","VT",
                        "add","mul","scale","sub","quo","at","lift","fsharp","R0","R1","R2",
                        "linked_projectors","interpolate","linear_lift","tighten","taylor","third_cuts"))
    a,b=[2*one,one],[2*one,-one]
    R=[add([r],scale(a,v),scale(mul(a,a),w)) for r,v,w in zip(R0,R1,R2)]
    V0=VT(zero)
    V1=sub(VT(one),V0)
    V=[add([v],scale(a,t)) for v,t in zip(V0,V1)]
    if other_side:
        A=lift(add(R1,scale(R2,4)))
        d=[one]
        degree,gd,fb,nb,ne,nd=(75,5,2,31,2,29)
        bound_early,bound_old,bound_new=(1<<20,8,1<<20)
    else:
        A=[add([v],scale(add(a,[one]),w)) for v,w in zip(R1,R2)]
        d=b
        degree,gd,fb,nb,ne,nd=(96,8,3,53,10,43)
        bound_early,bound_old,bound_new=(1<<17,2,1<<24)
    F,G,Hb,T0,delta,cal=project(R,A,V,d)
    assert len(F)==8 and len(G)==6
    assert max(map(len,F))<=9
    # In the second orientation the alternating model has R_a replaced
    # by R_1 modulo A, so the stated inner-degree bound holds exactly.
    assert all(v.contains0() for row in G for v in row[gd+1:])
    G=[row[:gd+1] for row in G]
    P=interpolate(u["ap"]["sylvester"](F,G),degree)
    assert len(P)==degree+1 and margin(P[-1])
    first=T0 if other_side else Hb
    S=quo(P,first)
    for _ in range(2):
        # Algebraically the same quotient; lowest-to-highest is better
        # conditioned for the degree-96 interpolation at these two poles.
        S=quo(S,delta) if other_side else quo(S[::-1],delta[::-1])[::-1]
    assert len(S)==degree-fb-4+1

    def local_eval(F,I):
        m=(I.lo+I.hi)//2
        return peval(taylor(F,Ball(m)),Ball(I.lo-m,I.hi-m))

    for factor,other,length in ((first,delta,fb),(delta,first,2)):
        assert len(factor)==length+1
        if length==2:
            assert (factor[1]*factor[1]-4*factor[0]*factor[2]).lo>0
        else:
            assert length==3
            signs=[peval(factor,(v-2)*one) for v in (-3,-2,1,2,3,4)]
            assert all((x*y).hi<0 for x,y in zip(signs[::2],signs[1::2]))
        boxes=cover(factor,90)
        assert len(boxes)==length
        df=[j*v for j,v in enumerate(factor) if j]
        for x in boxes:
            x=tighten(factor,x)
            assert x is not None
            a0=x+2
            sep(a0-1)
            sep(a0*(4-a0)-2)
            sep(local_eval(df,x))
            sep(local_eval(S,x))
            sep(local_eval(other,x))
            if factor is delta:
                sep(local_eval(F[-2],x))
                sep(u["bmodel"](lift(RT(a0)))[1][0])

    aa=cover(S,27)
    assert len(aa)==nb
    early, old_third, fresh_third=[],[],[]
    for x in aa:
        x=tighten(S,x)
        assert x is not None
        f,g=at(F,x),at(G,x)
        yy=linear_lift(f,g)
        if yy is None:
            C=f if margin(f[-1]) else g
            yy=[tighten(C,y) for y in cover(C,28)]
        yy=[y for y in yy if y is not None and not margin(peval(f,y)) and not margin(peval(g,y))]
        assert len(yy)==1
        Y=yy[0]
        a0,b0=x+2,2-x
        d0=peval(d,x)
        y,z=Y+1,1+3*Y/2
        Q=hull([one,a0,b0])
        hy,oy,oz,fy,N,BT,omega,eta,zeta=[peval(at(F,x),Y) for F in cal]
        G0=add(scale(at(A,x),omega),scale(VT(a0),-eta),scale(RT(a0),zeta))
        Gq,Fq=quo(G0,[-d0,one]),quo(fsharp(G0,a0,b0),[-d0,one])
        qcut=hy*oy*peval(Gq,z)+3*fy*oz*peval(Fq,z)
        if margin(qcut):
            early.append(qcut)
        else:
            cb,cw=third_cuts(a0,b0,y,z,Q,hy,oy,oz,fy,N,BT,terminal=a0,other_old=d0)
            old_third.append(cb)
            fresh_third.append(cw)
    assert len(early)==ne and len(old_third)==len(fresh_third)==nd
    assert min(map(margin,early))>bound_early*Ball.unit
    assert min(map(margin,old_third))>Ball.unit//bound_old
    assert min(map(margin,fresh_third))>Ball.unit//bound_new
    if other_side:
        print("Linked side terminal / other side old tau, zero masks: 2 old-first and 2 infinity fibers.")
        print("31 lifts: 2 actual second-row quotients and 29 old + 29 non-old third-row cuts.")
    else:
        print("Linked side terminal / tau=1, zero masks: 3 old-first and 2 infinity fibers.")
        print("53 lifts: 10 actual second-row quotients and 43 old + 43 non-old third-row cuts.")

def run(*, cases=(True,)):
    p=run_path(str(base/"sdirk16-nonsparse-linked-one-old-penultimate.py"))
    p["prepare"]()
    p["prepare"].__globals__["u"]["omega_guard"]()
    for other_side in cases:
        side_case(p,other_side=other_side)

if __name__=="__main__":
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896
        Ball.unit=1<<Ball.bits
        args=tuple(sys.argv[1:])
        cases={(): (True,), ("--both",): (True,False), ("--penultimate-one",): (False,)}
        assert args in cases, "use --both or --penultimate-one (without flags runs the original orientation)"
        run(cases=cases[args])
    finally:
        Ball.bits,Ball.unit=saved
