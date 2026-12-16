#!/usr/bin/env python3
"""Complementary linked T=1 / non-old penultimate, no masks."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent


def run():
    provider = run_path(str(base / "sdirk16-nonsparse-linked-one-old-penultimate.py"))
    provider["prepare"]()
    u = provider["prepare"].__globals__
    (Ball,one,zero,sep,margin,cover,peval,hull,RT,add,mul,scale,sub,quo,at,
     lift,xap,xmul,xsc,xneg,omega_polynomial,pyn,xeval,b_and_u,tighten,
     linear_lift,interpolate,third_cuts) = (
        u[k] for k in ("Ball","one","zero","sep","margin","cover","peval","hull","RT",
                       "add","mul","scale","sub","quo","at","lift","xap","xmul","xsc","xneg",
                       "omega_polynomial","pyn","xeval","b_and_u","tighten","linear_lift",
                       "interpolate","third_cuts"))
    ap, p = u["ap"], u["p"]
    u["u"]["omega_guard"]()

    # The unchanged terminal row is even in A=a-2, since it depends on r=4-A^2.
    F0, _, _, cal = provider["projectors"]()
    def in_r(f):
        assert all(c.contains0() for c in f[1::2])
        out = [f[::2][-1]]
        for c in f[::2][-2::-1]:
            out = add(mul(out,[4*one,-one]),[c])
        return out
    F = [in_r(f) for f in F0]

    # Inner variable r=ab, outer variable Y=y-1; X is the model variable.
    r = [zero,one]
    s = [-one,one/2]
    h = scale(s,3)
    X1 = [[-one],[one]]
    Q2 = [r,[-4*one],[one]]
    Q = xmul(X1,Q2)
    def md(P):
        J = [[zero]]+[scale(v,one/(j+1)) for j,v in enumerate(P)]
        return ap["xm"](xmul(X1,xap(J,xneg(P))),0)
    d0,d1,d2 = (md(P) for P in (Q2,Q,xmul(Q,X1)))
    O = omega_polynomial(tuple(ap["xm"](Q,j) for j in range(4)))
    Y,Z = pyn(0,1),pyn(0,Fraction(3,2))
    y,z = pyn(1,1),pyn(1,Fraction(3,2))
    ZmY = pyn(0,Fraction(1,2))
    HC = [add(scale(s,5),[2*one]),scale(add(s,[2*one]),-1)]
    Hy,Hz = xeval(HC,y),xeval(HC,z)
    Oy = xeval(O,y)
    Odd = xap([O[1]],xsc(xap(y,z),O[2]))
    t = [add(scale(s,4),[2*one]),scale(s,-6),s]
    D = xap([d2],xneg(xsc(Y,d1)))
    Em = xap(xsc(Hy,d0),xsc(t,d1))
    Hnum = xap(xmul(xap(Hy,xmul(Y,t)),Odd),xneg(xmul(t,Oy)))
    P = xap(xmul(xmul(Z,Oy),Em),xmul(D,Hnum))
    assert len(P)==6 and all(v.contains0() for v in P[-1])
    P = P[:-1]
    assert len(F)==8 and max(map(len,F))<=4 and max(map(len,P))<=5

    # Extra polynomial divides out the shared zero factors in the h2 elimination.
    B,U = b_and_u(lift(RT(one)))
    LR = xap([B[1]],xsc(xap(y,z),B[2]))
    TR = xap(xsc(xeval(U,z),[3*one]),xmul(pyn(-2,Fraction(1,2)),xeval(B,y)))
    S1 = xap(t,xmul(pyn(-2,Fraction(3,2)),Hy))
    Fc = xap(xmul(Hy,Hz),xsc(xap(xmul(Hy,pyn(-2,Fraction(5,2))),
                                         xsc(xeval(Q2,y),add(s,[2*one]))),[2*one]))
    Qend = xap(xmul(TR,xap(xmul(D,Fc),xneg(xmul(Hz,Em)))),
               xneg(xsc(xmul(LR,xap(xmul(D,S1),xneg(xmul(ZmY,Em)))),h)))

    projection = interpolate(ap["sylvester"](F,P),40)
    assert len(projection)==41 and margin(projection[-1])
    invalid = [84*one,-72*one,9*one,one]
    sat = quo(projection,invalid)
    assert len(sat)==38
    boxes = cover(invalid,90)
    assert len(boxes)==3
    for box,(lo,hi) in zip(boxes,((-15,-14),(1,2),(3,4))):
        assert lo*Ball.unit<box.lo<=box.hi<hi*Ball.unit
        sep(box-2)
        sep(box+2)
        sep(peval(sat,box))

    rr = cover(sat,70)
    assert len(rr)==29
    discarded=0
    end, third_a, third_b = [],[],[]
    for I in rr:
        I=tighten(sat,I)
        assert I is not None
        if I.lo>4*Ball.unit:
            discarded+=1
            continue
        assert I.hi<4*Ball.unit
        f,g=at(F,I),at(P,I)
        zz=linear_lift(f,g)
        if zz is None:
            J=f if margin(f[-1]) else g
            zz=[tighten(J,Z) for Z in cover(J,65)]
        zz=[Z for Z in zz if Z is not None and not margin(peval(f,Z)) and not margin(peval(g,Z))]
        assert len(zz)==1
        UY=zz[0]
        gate=peval(at(Qend,I),UY)
        if margin(gate):
            end.append(gate)
            continue
        A=-p["square_root"](4-I)
        a,b=2+A,2-A
        Uy,Uz=1+UY,1+3*UY/2
        hY,oY,oZ,fY,N,BT=[peval(at(w,A),UY) for w in cal[:6]]
        q=hull([one,a,b])
        ca,_=third_cuts(a,b,Uy,Uz,q,hY,oY,oZ,fY,N,BT,other_old=a)
        cb,_=third_cuts(a,b,Uy,Uz,q,hY,oY,oZ,fY,N,BT,other_old=b)
        third_a.append(ca)
        third_b.append(cb)
    assert (discarded,len(end),len(third_a),len(third_b))==(1,13,15,15)
    assert min(map(margin,end))>(1<<15)*Ball.unit
    assert min(map(margin,third_a))>0 and min(map(margin,third_b))>0
    print("Linked terminal 1 / non-old tau, zero masks: 3 analytic old-first fibers; 29 r boxes, one r>4.")
    print("28 lifts: 13 endpoint compatibility cuts and 15+15 actual third-old cuts.")
    print("Integer floor of third-cut margins at 2^-20 scale:",
          min(map(margin,third_a))*(1<<20)//Ball.unit,
          min(map(margin,third_b))*(1<<20)//Ball.unit)


if __name__ == "__main__":
    run_path(str(base/"sdirk16-triple-port.py"))
    from witness import Ball
    saved=Ball.bits,Ball.unit
    try:
        Ball.bits=896
        Ball.unit=1<<Ball.bits
        run()
    finally:
        Ball.bits,Ball.unit=saved
