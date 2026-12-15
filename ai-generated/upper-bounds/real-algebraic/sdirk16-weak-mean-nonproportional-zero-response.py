#!/usr/bin/env python3
"""Exclude the vanishing cubic-source response in the nonproportional chart."""
from math import isqrt
from pathlib import Path
from runpy import run_path
import sympy as sp

assert __debug__
base=Path(__file__).resolve().parent
provider=run_path(str(base/"sdirk16-weak-mean-nonproportional-first-one-terminal.py"))
Ball,one,zero,cover,hull,det,separated,m,head=[
    provider[key] for key in ("Ball","one","zero","cover","hull","det","separate","m","head")]
from witness import dot,peval

def M(f):
    assert len(f)<=len(m)
    return dot(m,f)

lo=isqrt(2*Ball.unit**2)
assert lo*lo<2*Ball.unit**2<(lo+1)**2
r2=Ball(lo,lo+1)


def quadratic(b,c):
    d=b*b-4*c
    assert d.lo>0
    e=Ball(isqrt(d.lo*Ball.unit),isqrt(d.hi*Ball.unit)+1)
    return [(-b-e)/2,(-b+e)/2]


def mu(x,f):
    return peval([zero]+[a/(i+1) for i,a in enumerate(f)],x)-peval(f,x)


def verify_third(y,z,c,C,ky,kz,margin):
    hull5=hull([y,z,c,C,one])
    e=M([zero]+hull5)/separated(M(hull5))
    sites=[y,z,one,C,e,c]
    for i,x in enumerate(sites):
        for w in sites[:i]:
            separated(x-w)
    d=[separated(M(hull(sites[:i]+sites[i+1:]))) for i in range(6)]
    p0,p1=ky*d[0],kz*d[1]
    f=hull([c,y,z])
    for u,du in zip(sites[2:5],d[2:5]):
        ku=(p0+(u-y)*(p1-p0)/(z-y))/du
        residual=separated((y-c)*ky*mu(u,f)-(u-c)*ku*mu(y,f)
                           +ky*ku*(u-y)*mu(c,f))
        assert margin*min(abs(residual.lo),abs(residual.hi))>Ball.unit
        print("Missing, first, second, third:",
              *[head["enclose"](x,9) for x in (c,y,z,u)],
              "residual:",head["enclose"](residual,9))
    return 3


Y,C,Z=sp.symbols("Y C Z")


def seval(x):
    return sp.Matrix([[x**j for j in range(4)]])


def smu(x):
    return sp.Matrix([[x**(j+1)/sp.Integer(j+1)-x**j for j in range(4)]])


# No head moments are used in either of these two exact local polynomials.
d0=sp.factor(sp.Matrix.vstack(smu(Y)[:,1:],seval(Y)[:,1:],smu(Z)[:,1:]).det())
assert sp.factor(24*d0-Y**4*Z*(Y-Z)*(Y*Z-2*Y-Z*Z+4*Z))==0
b=[smu(Y),smu(C),seval(Y),seval(C)]
N=[sp.factor(sp.Matrix.vstack(*[smu(Z) if j==i else f
                                for j,f in enumerate(b)]).det())
   for i in range(4)]
g=sp.cancel(-576*(N[0]*N[3]*(Z-Y)-N[2]*N[1]*(Z-C))/
            (C**2*Y**2*(Y-C)**3*(Z-C)**2*(Y-Z)**2))
g5=sp.Poly(g,Z)
assert g5.degree()==5
g3=sp.Poly(sp.rem(g.subs(Y,4-C),C*C-4*C+2,C),Z)
assert g3.as_expr()==-16*(2*Z**3-18*Z**2+33*Z-5).expand()


def enclose(expr,y,c):
    out=zero
    for (i,j),v in sp.Poly(expr,Y,C).terms():
        out+=(int(v.p)*one/int(v.q))*y**i*c**j
    return out


def ev(x):
    return [x**j for j in range(4)]


def me(x):
    return [x**(j+1)/(j+1)-x**j for j in range(4)]


zero_checks=nonzero_checks=0
for a in (2-r2,2+r2):
    for y in quadratic(-3-3*a/2,3*a):
        for z in quadratic(-y-4,2*y):
            f=hull([zero,y])
            ratio=y*mu(z,f)/separated(z*mu(y,f))
            zero_checks+=verify_third(y,z,zero,a,one,ratio,256)
    for scale in (1,3):
        c=scale*a
        C0=c/3
        ys=[4-c,2*c-1] if scale==1 else quadratic(-c-3,c)
        for i,y in enumerate(ys):
            p=g3 if scale==1 and i==0 else g5
            co=[enclose(p.nth(k),y,c) for k in range(p.degree()+1)]
            for z in cover(co):
                for j,x in enumerate([y,z,c,one,C0]):
                    for w in [y,z,c,one,C0][:j]:
                        separated(x-w)
                rows=[me(y),me(c),ev(y),ev(c)]
                D=separated(det(rows))
                n=[det(rows[:j]+[me(z)]+rows[j+1:]) for j in range(4)]
                kz=-n[1]*(y-c)/(D*(z-y))
                if not n[0].contains0():
                    ky=-n[1]*(z-c)/(n[0]*(z-y))
                else:
                    ky=-n[3]/separated(n[2])
                separated(ky)
                nonzero_checks+=verify_third(y,z,c,C0,ky,kz,2**24)

assert (zero_checks,nonzero_checks)==(24,66)
print("Vanishing cubic-source response: 24 zero-clock and 66 nonzero-clock exclusions.")
