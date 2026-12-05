#!/usr/bin/env python3
"""Exact reconstruction/rates/dual and rational replay for improved exact4 p5."""
from fractions import Fraction as Fq
from functools import lru_cache
from math import prod
import sympy as S
R=S.Rational;rt=S.sqrt(6)
u,v,k,w,a,s2,chi=S.symbols('u v k w a s2 chi')
U=2-4*u-a
D=v*(v-u)/a
B=(a*(s2-v/24)+(k-v)*U/24)/(k*(k-u)*(k-v))
p0=(U+u)/6;q0=(3*U+4*u)/24
ratio=(3*U+4*u-4*w*(U+u))/U
T=R(1,4)-(u+v)/3+u*v/2
# Analytic prescribed moments independent of singular B and w-k.
s1=(u+v)/12-u*v/6+B*k*(k-u)*(k-v)
s3=u/24+a*chi
cad=w/24+ratio*chi
cac2=u/8+a*cad+w*U/24
c2d=(v+w)/8-v*w/6+ratio*(s2-v/24)
c4=u/4+a*c2d+(k+w)*q0-k*w*p0
residuals=[20*s1-1,40*s2-1,60*s3-1,120*chi-1,30*cad-1,15*cac2-1,10*c2d-1,5*c4-1]
Z=10*u*v-5*u-5*v+3
def eq(x,y=0):assert S.cancel(x-y)==0
base={k:1,w:1,a:2-5*u,s2:R(1,40),chi:R(1,120)}
eq(B.subs(base),Z/(60*(1-u)*(1-v)))
for e in residuals:eq(e.subs(base))
eq(T-a*(R(1,8)-v/6)-q0+v*p0)
print('Exact base residuals and recovered lower moments pass.')
# Square identity polynomial quotient in abstract moment variables.
pp,qq=S.symbols('pp qq')
f=lambda x:x*(x-u)*(x-v)
HH=S.cancel(((k*pp-qq)**2*f(w)-(qq-w*pp)**2*f(k))/(k-w))
assert S.Poly(HH,u,v,k,w,pp,qq).as_expr()==HH
Hpol=HH.subs({pp:p0,qq:q0})
j=q0-w*p0
SS=(k-w)*T-24*B*j*f(k)/U
mstar=c4-u/2+u*u/3-2*a*c2d+u*a/4+a*a/20
eqQ=U*j*T/24-B*(mstar*SS-Hpol)
# On the t=0 slice Z=0, the equation is simply -u² T/576.
v0=(6-rt)/10;u0=(6+rt)/10
uZ=(5*v-3)/(10*v-5)
T0=S.cancel(T.subs(u,uZ))
eq(T0,-(10*v*v-12*v+3)/(60*(2*v-1)))
assert S.simplify(T0.subs(v,v0))==0 and S.simplify(S.diff(T0,v).subs(v,v0))!=0
assert S.simplify(uZ.subs(v,v0)-u0)==0
print('Square-identity polynomial and simple IFT root pass.')
# Derive the leading-rate linear forms exactly from the analytic moments.
h,K,A,F,H=S.symbols('h K A F H')
pert={k:1+K*h,w:1+(K+1)*h,a:2-5*u+A*h,s2:R(1,40)+F*h,chi:R(1,120)+H*h}
rates=[S.factor(S.diff(e.subs(pert),h).subs(h,0))for e in residuals]
z=(8+rt)/58
par={K:-5*z,A:-5*u0*z,F:-z/40,H:-z/120,u:u0,v:v0}
values=[S.simplify(x.subs(par,simultaneous=True))for x in rates]
ans=[-z,-z,-z,-z,4*z-R(3,4),z,R(3,4)-4*z,z/4]
for x,y in zip(values,ans):assert S.simplify(x-y)==0 and S.simplify(z-abs(x)).is_nonnegative
# A compact solved-moment minimax dual, valid for the plus branch.
rr=rates;aa=2-5*u;gg=20*u-6;qq0=gg/(5*u)
eq(A,2*rr[2]-aa*rr[3])
eq(5*u*K,6*rr[0]+4*rr[2]-3*aa*rr[1]-2*aa*rr[3])
eq(8*rr[5],-2*rr[2]+gg*(K+1))
dualc=[-6*qq0,3*aa*qq0,2-4*qq0,2*aa*qq0,8] # r1,r2,r3,r4,r6
eq(gg,sum(c*rr[i] for c,i in zip(dualc,[0,1,2,3,5])))
c0=[S.simplify(S.sympify(x).subs(u,u0))for x in dualc]
assert all(c.is_negative for c in c0[:4]) and c0[4].is_positive
assert S.simplify(sum(map(abs,c0))-(100*u0-24))==0
assert S.simplify(z-(20*u0-6)/(100*u0-24))==0
A0=R(1,3)+rt/8;constant=S.simplify(A0*z/6)
assert constant==R(41,4176)+rt/261
print('Leading rates:',*[str(x)for x in values])
print('Five active-rate minimax certificate passes; balanced constant',constant,float(constant))

@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    all0=[t for k in range(1,n)for t in trees(k)]
    def part(r,start):
        if not r:yield ()
        for i in range(start,len(all0)):
            t=all0[i];q=size(t)
            if q<=r:
                for x in part(r-q,i):yield (t,)+x
    return tuple(part(n-1,0))
def fraction(x):return Fq(int(x.p),int(x.q))
# Reconstruct exact rational tableau directly in the seven parameters, not
# from rounded symbolic floating values. All lower-eight identities hold.
def tableau(uu,vv,kk,ww,aa,ss2,cc):
    U0=2-4*uu-aa;D0=vv*(vv-uu)/aa
    B0=(aa*(ss2-vv/24)+(kk-vv)*U0/24)/(kk*(kk-uu)*(kk-vv))
    E0=(ss2-vv/24)/(B0*(kk-vv));zz=cc/(B0*D0)
    r0=(3*U0+4*uu-4*ww*(U0+uu))/U0
    b4=B0*r0/(kk-ww)
    b3=(Fq(1,8)-ww/6-r0*B0*E0)/((vv-ww)*D0)
    T0=Fq(1,4)-(uu+vv)/3+uu*vv/2
    b5=(T0-b4*kk*(kk-uu)*(kk-vv))/(ww*(ww-uu)*(ww-vv))
    b2=(Fq(1,2)-b3*vv-b4*kk-b5*ww)/uu;b1=1-b2-b3-b4-b5
    DD=(Fq(1,6)-b3*D0-b4*E0)/b5
    l3=(kk/24-ss2)/((kk-vv)*D0)
    x=D0/uu;y=(E0-zz*vv)/uu;s=B0/b5;tt=(l3-b4*zz)/b5
    rr=(DD-tt*vv-s*kk)/uu
    A0=((),(uu,),(vv-x,x),(kk-y-zz,y,zz),(ww-rr-tt-s,rr,tt,s))
    return A0,(b1,b2,b3,b4,b5)
def weight(A,b):
    @lru_cache(None)
    def phi(t):
        if not t:return (Fq(1),)*5
        return tuple(prod(x)for x in zip(*(av(s)for s in t)))
    @lru_cache(None)
    def av(t):
        q=phi(t);return tuple(sum(a*q[j]for j,a in enumerate(row))for row in A)
    return lambda t:sum(x*y for x,y in zip(b,phi(t))),lambda v:tuple(sum(a*v[j]for j,a in enumerate(row))for row in A)
# Rational near-opt parameters, to test exact rational proofs of lower
# order, while the IFT path above has the exact optimized radicals.
K0=R(-9,10);A0r=R(-19,25);F0=R(-9,2000);H0=R(-3,2000);lam=R(1,4)
for n in (1000,10000,100000,1000000,100000000):
    eps=R(1,n);hh=lam*eps*eps;uu=(eps+5*v-3)/(10*v-5)
    sub={u:uu,k:1+K0*hh,w:1+(K0+1)*hh,a:2-5*uu+A0r*hh,
         s2:R(1,40)+F0*hh,chi:R(1,120)+H0*hh}
    # Get exact rational equation in v only. Only its numerator matters
    # for bisection; denominators nonzero on the enclosing root interval.
    poly=S.Poly(S.fraction(S.cancel(eqQ.subs(sub,simultaneous=True)))[0],v)
    lo=R(33,100);hi=R(38,100);lo0=poly.eval(lo);hi0=poly.eval(hi);assert lo0*hi0<0
    while hi-lo>eps**8:
        mid=(lo+hi)/2;val=poly.eval(mid)
        if not val:lo=hi=mid;break
        if val*lo0>0:lo,lo0=mid,val
        else:hi=mid
    vv=(lo+hi)/2;uu0=uu.subs(v,vv)
    coords=[uu0,vv,sub[k],sub[w],sub[a].subs(v,vv),sub[s2],sub[chi]]
    A1,b1=tableau(*[fraction(S.cancel(q))for q in coords])
    W,mv=weight(A1,b1)
    for i in range(1,5):
        for t in trees(i):assert fac(t)*W(t)==1
    c=mv([Fq(1)]*5);d=mv(c);srv=lambda x:sum(b*y for b,y in zip(b1,x))
    assert srv(mv(tuple(x*y for x,y in zip(c,d))))==fraction(sub[s2])
    assert srv(mv(mv(d)))==fraction(sub[chi])
    residual=[fac(t)*W(t)-1 for t in trees(5)]
    delta=max(map(abs,residual));cap=max(Fq(1),*map(abs,b1),*[abs(x)for row in A1 for x in row])
    Q0=20*srv(tuple(x*x for x in d))-1
    assert delta<Fq(1,4)*fraction(hh)
    assert abs(Q0)<fraction(eps**4)
    print('1/eps',n,'u,v',float(uu0),float(vv),'delta/h',float(delta/fraction(hh)),
          'eps*M',float(cap/n),'delta*M²',float(delta*cap*cap),'Qres',float(Q0),flush=True)
print('All exact lower-eight weights and selected moments passed in rational replays.')
