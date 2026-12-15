"""Receiver moment rank and a dependent-case chronology exclusion."""
from math import isqrt
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
data=run_path(str(base/"sdirk16-weak-mean-dependent.py"))
from witness import Ball, dot, hull, peval

m,head,zero,one=(data[k] for k in ("m","head","zero","one"))
sqrt2=data["b"]-2
M=lambda f:dot(m,f)
R=lambda f:[a-b for a,b in zip([zero]+[x/(j+1) for j,x in enumerate(f)],f+[zero])]

def syl(p,q,d):
    assert len(p)==len(q)==d+1
    return head["det"]([[zero]*j+s+[zero]*(d-1-j) for s in (p,q) for j in range(d)])

def mul(p,q):
    out=[zero]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j]+=x*y
    return out

def sub(p,q):
    return [a-b for a,b in zip(p,q)]

def lin(f,g,j):
    # f and g have ALREADY had R or R^2 applied.
    return [dot(m[j:],g),-dot(m[j:],f)]

def roots(p):
    c,b,a=p
    delta=b*b-4*a*c
    assert not a.contains0()
    if delta.hi<0:
        return []
    assert delta.lo>0
    r=Ball(isqrt(delta.lo*Ball.unit),isqrt(delta.hi*Ball.unit)+1)
    return [(-b-r)/(2*a),(-b+r)/(2*a)]

def separated(x,bits):
    return not x.contains0() and min(abs(x.lo),abs(x.hi))>=(Ball.unit>>bits)

tested=empty=0
for a,b in ((2-sqrt2,2+sqrt2),(2-sqrt2,3-2*sqrt2),(2+sqrt2,3+2*sqrt2)):
    Q=hull([a,b])
    RQ, RXQ, RX2Q=(R([zero]*j+Q) for j in range(3))
    rank_m=[dot(m[j:],RQ) for j in range(4)]
    rank_n=[dot(m[j:],RXQ) for j in range(3)]
    assert separated(head["det"]([rank_m[:3],rank_m[1:],rank_n]),12)

    A0,A1=[lin(R(RQ),R(RXQ),j) for j in range(2)]
    B0,B1,B2=[lin(RQ,RXQ,j) for j in range(3)]
    C0,C1=[lin(RXQ,RX2Q,j) for j in range(2)]
    Kb=sub(mul(B1,A0),mul(B0,A1))
    Kc=sub(mul(C1,A0),mul(C0,A1))
    assert not syl(A0,A1,1).contains0()
    assert not syl(Kb,Kc,2).contains0()

    u_one=roots(sub(Kc,Kb))
    P_one=roots(sub(mul(sub(B2,B1),A0),mul(sub(B1,B0),A1)))
    Tl=sub(A1,A0)
    T_one=[-Tl[0]/Tl[1]]
    for pos,ys in enumerate(([one],u_one,P_one,T_one)):
        if not ys:
            empty+=1
        for y in ys:
            T=peval(A1,y)/peval(A0,y)
            u=peval(Kc,y)/peval(Kb,y)
            B5=hull([a,b,y,u,T])
            if pos==2:  # the penultimate clock is 1
                gap=M(hull([a,b,y,u,T,one]))
            else:
                P=M([zero]+B5)/M(B5)
                gap=peval(B2,y)-(P+T)*peval(B1,y)+P*T*peval(B0,y)
            assert separated(gap,9)
            tested+=1
assert (empty,tested)==(4,10)
print("Receiver rank at least three; missing slots 2 and 3 excluded by 4 negative discriminants and 10 exact residuals.")
