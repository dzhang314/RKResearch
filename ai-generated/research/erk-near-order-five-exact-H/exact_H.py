#!/usr/bin/env python3
"""Five-stage approximate order5 with all twelve retained identities exact.
Exact symbolic construction, simple-root condition, growth constants, and
rational finite replays. No numerical error minimization.
"""
from pathlib import Path
from fractions import Fraction as F
import sympy as S
from functools import lru_cache
from math import prod
R=S.Rational;u,v,w,t=S.symbols('u v w t')
Z=10*u*v-5*u-5*v+3
L=50*u*v-20*u-20*v+9
P=Z+(w-1)*L
D=v*(v-u)/(2-5*u)
B=Z/(60*(1-u)*(1-v))
z=1/(120*B*D)
E=(3-5*v)/(120*(1-v)*B)
x=D/u;y=(E-z*v)/u
b3=(5*u-2)*(10*v*w-10*v-2*w+3)/(60*v*(u-v)*(v-1)*(v-w))
b4=(8*w-7)*B/(w-1)
b5=-P/(60*w*(u-w)*(v-w)*(w-1))
b2=(R(1,2)-b3*v-b4-b5*w)/u;b1=1-b2-b3-b4-b5
l3=1/(60*(1-v)*D);l2=(R(1,6)-l3*v-B)/u
s=B/b5;tt=(l3-b4*z)/b5;rr=(l2-b3*x-b4*y)/b5
F0=w*(u-w)*(20*v*w-15*v-9*w+6)/(2*P)
A=((),(u,),(v-x,x),(1-y-z,y,z),(w-rr-tt-s,rr,tt,s))
b=(b1,b2,b3,b4,b5)
def identity(q):assert S.cancel(q)==0
def symbolic():
    # Verify reconstruction and every retained condition through simpler moments.
    identity(rr*u+tt*v+s-F0)
    identity(sum(b)-1)
    for k,a in [(1,R(1,2)),(2,R(1,3)),(3,R(1,4))]:
        identity(b2*u**k+b3*v**k+b4+b5*w**k-a)
    for k,a in [(1,R(1,6)),(2,R(1,12)),(3,R(1,20))]:
        identity(l2*u**k+l3*v**k+B-a)
    identity(b3*D+b4*E+b5*F0-R(1,6))
    identity(b3*v*D+b4*E+b5*w*F0-R(1,8))
    identity(l3*D+B*E-R(1,24))
    identity(l3*v*D+B*E-R(1,40))
    identity(B*z*D-R(1,120))
    identity(u*(l3*D+B*E)+B*z*v*(v-u)-R(1,60))
    # Generic residual formulas for the four remaining non-Q trees.
    r4=5*(b2*u**4+b3*v**4+b4+b5*w**4)-1
    rC2=10*(b3*v*v*D+b4*E+b5*w*w*F0)-1
    rCA=15*(b3*v*u*D+b4*(u*E+z*v*(v-u))+
            b5*w*(u*F0+tt*v*(v-u)+s*(1-u)))-1
    rchain=30*(b4*z*D+b5*w*(tt*D+s*E))-1
    for a,q in [(r4,-(w-1)*L/12),(rC2,(20*v-9)*(w-1)/12),(rCA,(10*u-3)*(w-1)/4),(rchain,-3*(w-1)/4)]:
        identity(a-q)
    q=20*(b3*D*D+b4*E*E+b5*F0*F0)-1
    num=S.cancel(12*(5*u-2)*Z*P*q);assert S.Poly(num,u,v,w).as_expr()==num
    identity(num.subs(w,1)+5*u*u*(5*v-2)*(40*u*v-15*u-15*v+6))
    vv=(5*v-3)/(10*v-5)
    N0=S.factor(num.subs({w:1,u:vv}))
    identity(N0+(5*v-3)**2*(5*v-2)*(10*v*v-12*v+3)/(5*(2*v-1)**3))
    print('All 12 retained identities, remaining 4 residual formulas, and Q numerator polynomial/limit pass.',flush=True)
    # Audit the necessary identities used for the all-H exclusion. They
    # come from moments and support, not from a generic-clock assumption.
    K=S.Matrix([[R(1,12)-u/6,R(1,24)],[R(1,20)-u/12,R(1,40)]])
    identity(K.det()+u/1440)
    identity(R(1,12)-u/6-(2-5*u)/24-u/24) # B J
    identity(R(1,3)-u/2-(2-5*u)/6-u/3)   # b Pvec
    identity(R(1,4)-u/3-(2-5*u)/8-7*u/24) # b C Pvec
    identity((R(1,20)-(u+v)/12+u*v/6)-Z/60)
    matched=(7-8*w)*(3-5*v)/(120*(1-v))
    residue=R(1,8)-w/6-matched
    identity(residue-(10*v*w-10*v-2*w+3)/(60*(v-1)))
    identity(residue.subs(w,v)-(10*v*v-12*v+3)/(60*(v-1)))
    # Recover the generic-output weight b5 from x(x-u)(x-v).
    recovered_b5=(R(1,4)-(u+v)/3+u*v/2-b4*(1-u)*(1-v))/(w*(w-u)*(w-v))
    identity(recovered_b5-b5)
    # These four identities are obtained directly for ALL H tableaux.
    bCad=w/24+(7-8*w)/120
    bCAc2=u/8+(2-5*u)*bCad+w*u/24
    bC2d=(v+w)/8-v*w/6+(7-8*w)*(3-5*v)/120
    bc4=u*(7-w)/24+u/4+(2-5*u)*bC2d
    for a,q in [(30*bCad-1,-3*(w-1)/4),(15*bCAc2-1,(10*u-3)*(w-1)/4),
                (10*bC2d-1,(20*v-9)*(w-1)/12),(5*bc4-1,-(w-1)*L/12)]:
        identity(a-q)
    # Bounded/unbounded clock limit certificates. No nonsingularity
    # assumption occurs before the corresponding limits justify it.
    assert num.subs({u:R(2,5),v:1,w:1})==-R(12,5)
    assert S.degree(num,v)<=3
    identity(S.Poly(num.subs(w,1),v).coeff_monomial(v*v)+125*u*u*(8*u-3))
    assert S.Poly(num.subs(w,1),v).coeff_monomial(v*v).subs(u,R(1,2))==-R(125,4)
    print('Necessary moment identities, generic reconstruction and both clock-limit obstructions pass.',flush=True)
    # Select each simple limiting root and derive exact leading constants.
    for sign in (1,-1):
        vv=(6-sign*S.sqrt(6))/10;uu=(6+sign*S.sqrt(6))/10;sub={u:uu,v:vv}
        assert S.simplify(N0.subs(v,vv))==0 and S.simplify(S.diff(N0,v).subs(v,vv))!=0
        assert S.simplify((1-uu)*(1-vv))==R(1,10)
        d0=S.simplify(D.subs(sub));z0=S.simplify(1/(20*d0));e0=S.simplify((3-5*vv)/(20*(1-vv)))
        y0=S.simplify((e0-z0*vv)/uu);a0=S.simplify(-z0-y0)
        al=max(map(abs,[z0,y0,a0]),key=float);cc=max([abs((20*vv-9)/12),abs((10*uu-3)/4),R(3,4)],key=float)
        la=S.simplify(1/(6*al));constant=S.simplify(cc*al/6)
        exact=(R(7,96)+17*S.sqrt(6)/576)if sign==1 else (R(1,12)+5*S.sqrt(6)/192)
        assert S.simplify(constant-exact)==0
        print('branch u,v',float(uu),float(vv),'scaled A43,A42,A41',*[str(S.radsimp(a))for a in (z0,y0,a0)],
              'A0,C0',str(S.radsimp(al)),str(S.radsimp(cc)),'optimal lambda',str(S.radsimp(la)),
              'lim delta M^2',str(exact),float(exact),flush=True)
        # b-only Q stability conditioning limit under independent relative perturbations.
        print('  lim t^3 kappa_(Q,b) at balanced lambda',str(S.simplify(20*e0**2/(3*la))),
              'lim delta*kappa_(2,A)',str(S.simplify(4*cc*al/3)),flush=True)
    return num
@lru_cache(None)
def size(q):return 1+sum(map(size,q))
@lru_cache(None)
def tree(n):
    if n==1:return ((),)
    all0=[q for k in range(1,n)for q in tree(k)]
    def part(r,start):
        if not r:yield ()
        for i in range(start,len(all0)):
            q=all0[i];k=size(q)
            if k<=r:
                for a in part(r-k,i):yield (q,)+a
    return tuple(part(n-1,0))
@lru_cache(None)
def fac(q):return size(q)*prod(map(fac,q))
def exact_weights(A,b):
    @lru_cache(None)
    def ph(q):
        if not q:return (F(1),)*5
        return tuple(prod(z)for z in zip(*(ax(k)for k in q)))
    @lru_cache(None)
    def ax(q):p=ph(q);return tuple(sum(x*p[j]for j,x in enumerate(row))for row in A)
    return lambda q:sum(x*y for x,y in zip(b,ph(q)))
def rational(x):return F(int(x.p),int(x.q))
def replay(num):
    # Rational lambda near the optimized algebraic lambda. Bisection on the
    # polynomial numerator, NOT unconstrained numerical fitting, provides
    # rational v approximations; every retained identity remains exact.
    lam=R(1,4);pol=S.cancel(num.subs({u:(t+5*v-3)/(10*v-5),w:1+lam*t*t}))
    top=S.fraction(pol)[0]
    def scalar(q):return rational(q)
    for m in (10**3,10**4,10**5,10**6,10**8):
        t0=R(1,m);p=S.Poly(top.subs(t,t0),v)
        lo,hi=R(33,100),R(38,100);a=p.eval(lo);c=p.eval(hi);assert a*c<0,(m,a,c)
        while hi-lo>t0**6:
            mid=(lo+hi)/2;s0=p.eval(mid)
            if not s0:lo=hi=mid;break
            if a*s0>0:lo=mid;a=s0
            else:hi=mid;c=s0
        vv=(lo+hi)/2;uu=(t0+5*vv-3)/(10*vv-5);ww=1+lam*t0*t0;sub={u:uu,v:vv,w:ww}
        A1=tuple(tuple(scalar(S.cancel(q.subs(sub)))for q in row)for row in A)
        b1=tuple(scalar(S.cancel(q.subs(sub)))for q in b);W=exact_weights(A1,b1)
        for n in range(1,5):
            for q in tree(n):assert fac(q)*W(q)==1
        r=[fac(q)*W(q)-1 for q in tree(5)]
        tall=[q for q in tree(5)if len(q)==1];assert len(tall)==4 and all(fac(q)*W(q)==1 for q in tall)
        delta=max(map(abs,r));cap=max(F(1),*map(abs,b1),*[abs(q)for row in A1 for q in row])
        assert delta>0 and delta<F(2,m*m)
        c=[sum(row)for row in A1];d=[sum(a*c[j]for j,a in enumerate(row))for row in A1]
        k1=sum(map(abs,b1));k2=2*sum(abs(a*w0)for row,w0 in zip(A1,b1)for a in row)
        kQ=20*sum(abs(a*z*z)for a,z in zip(b1,d))
        print('1/t',m,'u,v',float(uu),float(vv),'delta/t²',float(delta*m*m),
              't*M',float(cap/m),'delta*M²',float(delta*cap*cap),
              'delta*kappa2,A',float(delta*k2),'t*kappa1',float(k1/m),'t³*kappaQ,b',float(kQ/m**3),flush=True)
if __name__=='__main__':replay(symbolic())
