#!/usr/bin/env python3
"""In the proportional weak-mean chart no old root of Q can be second live."""
from itertools import combinations
from math import isqrt
from pathlib import Path
from runpy import run_path

import sympy as s

assert __debug__
X,c,d=s.symbols("X c d")
Q=(X-c)*(X-d)
J=lambda p:s.integrate(s.expand(p),X)
P,G=J(Q),J(X*Q)
def affine(f):
    return s.cancel(((X-d)*f(c)-(X-c)*f(d))/(c-d))
beta=lambda x:s.cancel(G.subs(X,x)/P.subs(X,x))
Gbar=s.cancel((G+(Q-P)*affine(beta))/Q)
assert s.Poly(Gbar,X).degree()==2
first_gate=s.cancel(X-beta(c)-(c-X-2)*(Gbar-X))

root=s.sqrt(2)
K=s.QQ.algebraic_field(root)
pairs=((2-root,2+root),(2-root,3-2*root),(2+root,3+2*root))
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball,hull,integ,peval,replay_root

_,v,w,p3,gamma,_,_=replay_root(head["packet"]/"root.json")
hull_head=hull([1-gamma*x for x in (v,w,p3)])
moments=[integ(hull_head,j)/gamma**j for j in range(7)]
zero,one=Ball.fromval(0),Ball.fromval(1)
det=head["det"]

def sep(v):
    assert not v.contains0()
    return v

rows=[[moments[i+j] for j in range(5)] for i in range(3)]+[
    [moments[i+j+1]/(j+1) for j in range(5)] for i in range(2)]
den=sep(det(rows))
def solve(b):
    return [det([[b[i] if j==k else rows[i][j] for j in range(5)]
                  for i in range(5)])/den for k in range(5)]
R0,R1,R2,V0,V1=map(solve,([one,zero,zero,one,zero],[zero,one,zero,zero,one],
                        [zero,zero,one,zero,zero],[zero,zero,zero,one,zero],
                        [zero,zero,zero,zero,one]))
def RT(t):
    return [a+t*b+t*t*c for a,b,c in zip(R0,R1,R2)]
def VT(t):
    return [a+t*b for a,b in zip(V0,V1)]

def M(f):
    assert len(f)<=len(moments)
    return sum(a*b for a,b in zip(moments,f))
def JN(f):
    return [zero]+[a/(j+1) for j,a in enumerate(f)]
def quadratic(co):
    a,b,c=co
    D=b*b-4*a*sep(c)
    assert D.lo>0
    r=Ball(isqrt(D.lo*Ball.unit),isqrt(D.hi*Ball.unit)+1)
    return [(-b-r)/(2*c),(-b+r)/(2*c)]

k=isqrt(2*Ball.unit**2)
assert k*k<2*Ball.unit**2<(k+1)*(k+1)
r2=Ball(k,k+1)
def parts(z):
    p,q=([K.dom.zero]*2+K.convert(z).to_list())[-2:]
    return s.Rational(q.numerator,q.denominator),s.Rational(p.numerator,p.denominator)
def rat(x):
    return one*int(x.p)/int(x.q)
def enclose(z):
    a,b=parts(z)
    return rat(a)+r2*rat(b)

def first_roots(f):
    data=[parts(f.rep.nth(j)) for j in range(f.degree()+1)]
    A,B=[sum(p[j]*X**i for i,p in enumerate(data)) for j in (0,1)]
    norm=s.Poly(A*A-2*B*B,X,domain=s.QQ)
    assert not norm.is_zero
    co=[rat(a)+r2*rat(b) for a,b in data]
    for (lo,hi),_ in norm.intervals(eps=s.Rational(1,2**90)):
        y=Ball(rat(lo).lo,rat(hi).hi)
        assert not y.contains0()
        if peval(co,y).contains0():
            yield y

cnt_y=cnt_t=cnt_gate=0
for pair in pairs:
    for C,D in (pair,pair[::-1]):
        f=s.Poly(first_gate.subs({c:C,d:D}),X,domain=K)
        assert f.degree()==(1 if pair==pairs[0] else 3)
        assert all(f.eval(v)!=0 for v in (0,1,C,D))
        cc,dd=enclose(C),enclose(D)
        Q0=hull([cc,dd])
        JQ=JN(Q0)
        pc,pd=map(sep,(peval(JQ,cc),peval(JQ,dd)))
        def L(F,x):
            a,b=peval(F,cc)/pc,peval(F,dd)/pd
            return ((x-dd)*a-(x-cc)*b)/sep(cc-dd)
        def F(F0,A,x):
            return peval(F0,x)+A*L(F0,x)

        for y in first_roots(f):
            cnt_y+=1
            for v in (y,y-one,y-cc,y-dd):
                sep(v)
            qy=sep(peval(Q0,y))
            ay=qy-peval(JQ,y)
            def r_c(P):
                return peval(P,cc)/pc+(cc-y-2)*F(P,ay,y)/qy
            for T in quadratic([r_c(V) for V in (R0,R1,R2)]):
                cnt_t+=1
                fixed=[y,cc,dd,T,one]
                for x,z in combinations(fixed,2):
                    sep(x-z)
                B5=hull(fixed)
                w=M([zero]+B5)/sep(M(B5))
                for x in fixed:
                    sep(w-x)
                terminal=RT(T)
                penultimate_dir=VT(T)
                lam=sep(F(terminal,ay,y)/qy)
                JXQ=JN([zero]+Q0)
                ell=(F(JXQ,ay,y)-y*qy)/qy
                P=[a-y*b-(ell/lam)*c for a,b,c in zip(JXQ,JQ+[zero],terminal)]
                for u,later in ((one,w),(w,one)):
                    au=((u-y)*peval(Q0,u)-peval(P,u))/sep(L(P,u))
                    zu=-F(terminal,au,u)/lam
                    def r_u(K0):
                        return F(K0,au,u)+zu*F(K0,ay,y)/qy
                    for tau in (dd,later):
                        Rtau=RT(tau)
                        gate=r_c(Rtau)*r_u(penultimate_dir)-r_c(penultimate_dir)*r_u(Rtau)
                        sep(gate)
                        assert min(abs(gate.lo),abs(gate.hi))>8*Ball.unit
                        cnt_gate+=1
assert (cnt_y,cnt_t,cnt_gate)==(14,28,112)
print("Proportional second-old exclusion: 14 first, 28 terminal, 112 two-model gates.")
