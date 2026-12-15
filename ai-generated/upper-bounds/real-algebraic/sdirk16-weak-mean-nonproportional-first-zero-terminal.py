#!/usr/bin/env python3
"""First-live-0 terminal exclusion for the generic singleton mean chart."""
from pathlib import Path
from runpy import run_path
import sympy as sp

assert __debug__
base=Path(__file__).resolve().parent
p=run_path(str(base/"sdirk16-weak-mean-nonproportional-first-one-terminal.py"))
Ball,one,zero,head,cover,quadratics,terminal_gates,separate=[
    p[k] for k in ("Ball","one","zero","head","cover",
                   "quadratics","terminal_gates","separate")]

c,C,z=sp.symbols("c C z")


def mu(x,j):
    return x**(j+1)/sp.Integer(j+1)-x**j


# Work on X,X^2,X^3, where evaluation at the first clock 0 vanishes.
D=sp.factor(sp.Matrix([[mu(c,j),c**j,mu(z,j)] for j in (1,2,3)]).det())
P=z*z-(c+4)*z+2*c
assert sp.factor(24*D-c**4*z*(z-c)*P)==0

# Coordinates of mu_z in the basis (mu_c, ev_c, ev_0).
d2=c**4/6
a=sp.cancel((mu(z,1)*c*c-mu(z,2)*c)/d2)
b=sp.cancel((mu(c,1)*mu(z,2)-mu(c,2)*mu(z,1))/d2)
e=z-1-a*(c-1)-b
source_den=c*(3*C-c)
H=sp.Poly(sp.cancel((-6*C*e+(b-a*(z-c)/z)*source_den)/
                   (-(z-c)/(c*c))),c,C,z,domain=sp.ZZ).as_expr()
assert (sp.degree(H,z),sp.degree(H,C))==(2,1)
Rc=sp.Poly(sp.exquo(sp.resultant(P,H,z),-2*c,c,C),c)
assert Rc.degree()==4


def enclose(f,z0=zero,c0=zero,C0=zero):
    return sum((int(v.p)*one/int(v.q))*z0**i*c0**j*C0**k
               for (i,j,k),v in sp.Poly(f,z,c,C).terms())


def coeffs(f,z0=zero,c0=zero,C0=zero):
    return [enclose(f.nth(i),z0,c0,C0) for i in range(f.degree()+1)]


def frames():
    q=p["isqrt"](2*Ball.unit**2)
    assert q*q<2*Ball.unit**2<(q+1)**2
    root2=Ball(q,q+1)
    for old in (2-root2,2+root2):
        for z0 in quadratics(*coeffs(sp.Poly(P,z),c0=old)):
            h0,h1=coeffs(sp.Poly(H,C),z0=z0,c0=old)
            yield old,-h0/separate(h1),z0
        count=0
        for c0 in cover(coeffs(Rc,C0=old)):
            for z0 in quadratics(*coeffs(sp.Poly(P,z),c0=c0)):
                if enclose(H,z0,c0,old).contains0():
                    count+=1
                    yield c0,old,z0
        assert count==2


checked=0
for c0,C0,z0 in frames():
    for v in (c0,c0-one,C0,C0-one,c0-C0,z0,z0-one,z0-c0,z0-C0,3*C0-c0):
        separate(v)
    ky=-6*C0/(c0*(3*C0-c0))
    kz=(3*c0*z0-6*c0-2*z0*z0+6*z0)/(c0*c0)
    term_c,term_other=map(separate,terminal_gates(zero,z0,c0,ky,kz))
    assert all(min(abs(v.lo),abs(v.hi))>Ball.unit for v in (term_c,term_other))
    print("Missing/other/second:",*[head["enclose"](v,9) for v in (c0,C0,z0)],
          "terminal gates:",head["enclose"](term_c,9),head["enclose"](term_other,9))
    checked+=1
assert checked==8
print("First-live-0 generic singleton branch: all eight terminal fibers excluded.")
