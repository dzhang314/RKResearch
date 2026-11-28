#!/usr/bin/env python3
"""Opposite D endpoints, mixed counts two-D / one-D, constant M, rear star."""
from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

H,h=field("h",QQ)
HR=H.ring
PR,t=ring("t",H)
Z,O=H.zero,H.one
m=1+h
def L4(x):
    return x**4-x*x*(6*m*m/7)+3*m**4/35
def kap(v):
    return 1+2*v-v*v
def den(v):
    return -2+v+4*v*v-v**3
def q(v):
    return 1+4*v-4*v*v+4*v*v*(3*v-2)/den(v)
def interp(xs,gs):
    p=PR.zero
    for i,(x,g) in enumerate(zip(xs,gs)):
        f=PR.one
        for j,y in enumerate(xs):
            if i!=j:
                f=f*(t-y)/(x-y)
        p+=g*f
    return p
def at(p,x):
    return sum((g if k==0 else g*x**k for (k,),g in p.items()),Z)
def strip(p,guards):
    assert p
    for g in guards:
        while p.degree()>0:
            f=p.gcd(g.numer)
            if f.degree()==0:
                break
            p=p.exquo(f)
    return p.monic()
def safe(guards,fs):
    for f in fs:
        assert strip(f.denom,guards).degree()==0

sigma=(h*h-3*m*m/5)/L4(h)
R=6*m*m/7+1/sigma-h*h
pot=t*(t*t-R)
d=kap(2*h)/2
J=-2*L4(h)/d
a=h-1
delta=R-3*a*a
p=4*a*a-R
P=t*t-2*a*t+p
base=(m,h,L4(h),h*h-3*m*m/5,d,a,p,delta,delta-1,2-delta)
for star in (False,True):
    if star:
        s,g,fg=2-3*h,d,(2*h-1,2*h-2)
    else:
        u=2*h
        s,g,fg=3*h,q(u)/2,(3*u-2,den(u),q(u))
    K=g/at(pot,s)
    Gpair=-2*K*a*p
    lam=2*Gpair/(2-delta)
    guards=(*base,*fg,s-h,s+h,at(pot,s),lam,d-lam/2,
            *(at(P,x) for x in (-h,h,s)))
    assert all(guards)
    assert not ((K*pot-Gpair).rem(P))
    A=interp((-h,h,s),
          (2*lam*L4(h)-J/2,-J*(d+lam/2),lam*L4(s)/g-J*g))
    a0,a2=A.get((0,),Z),A.get((2,),Z)
    tr=((10-5*m/3)*sigma*a2+(10-10*m/9)*sigma*a0/(m*m)
             -35*((6-m)*a0+m*m*(6-5*m/3)*a2)/(12*m**4))
    four=(lam*L4(t)-Gpair*A-J*Gpair*Gpair).rem(P)
    rows=(tr,four.get((0,),Z),four.get((1,),Z))
    safe(guards,(*guards,sigma,R,K,Gpair,lam,*A.values(),*rows))
    R0=HR.zero
    degrees=[]
    for f in rows:
        if f:
            ff=strip(f.numer,guards)
            degrees.append(ff.degree())
            R0=R0.gcd(ff) if R0 else ff
    assert R0
    print("front star",star,"row degrees",degrees,"gcd",R0.degree(),flush=True)
    assert R0.degree()==0
