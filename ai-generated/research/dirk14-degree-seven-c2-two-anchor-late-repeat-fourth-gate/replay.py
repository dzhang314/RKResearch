#!/usr/bin/env python3
"""Undivided fourth scalar+mark elimination on the actual separated repeat."""
from fractions import Fraction as Fr
from hashlib import sha256
import importlib.util
from pathlib import Path
import sys
from sympy import Poly, Rational as Q, cancel, factor, integrate, prod, symbols

def symbolic():
    t,s,x,g=symbols("t s x g")
    J=lambda p,y:integrate(p,t).subs(t,y)
    h=1/(2*(1-s));mu=(1-s)*(1-3*s)/3
    R=s*s*(s-3)/(6*mu)
    Ts=cancel((Q(3,4)*s**4-s*s/(2*(1-s))*(1-s**3))/R)
    T1=cancel((h*s**3+1-h-Q(1,4))/h)
    As=cancel(s+s*s/(2*(1-s))-R-s*s/(2*(1-s))*h/R)
    A1=1-h
    T=T1+(Ts-T1)*(x-1)/(s-1)
    A=A1+(As-A1)*(x-1)/(s-1)
    ns=[s,Q(1),x]
    cards=[prod((t-b)/(a-b)for b in ns if b!=a) for a in ns]
    W=[cancel(J(p,x)+mu*g*Poly(p,t).nth(2))for p in cards]
    poly=Poly(cancel(R*(W[0]-g)+h*W[1]+g*W[2]-g*A),g)
    C=prod(t-a for a in ns)
    L=J(C,x);F=cancel(T-(s+1+x)*mu)
    G=poly.nth(2)*L*L-poly.nth(1)*L*F+poly.nth(0)*F*F
    res=x*x*(x-s)*(s-1)*(x-1)*(s*s*x+2*s*s-6*s*x+2*s+x)**2/(48*(s-3)**2*(3*s-1))
    assert cancel(G-res)==0
    d=s*s-6*s+1
    X=-2*s*(s+1)/d
    assert cancel(((-L/F).subs(x,X))-4*s*s*(s-3)*(s+1)*(s*s-4*s+1)/((s-1)*d**3))==0
    print("actual fourth scalar and marked eliminant, with no division by its pivot")
def fixed():
    base=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-c2-two-anchor-late-repeat-three"
    assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()=="afbc05dd234a5912f3dbe587539e2a3e1134edf09fcef58a6be0361df55f851f"
    sys.path.insert(0,str(base))
    spec=importlib.util.spec_from_file_location("late_three",base/"replay.py")
    old=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    sys.path.pop(0)
    v=old.cert()
    s,t=v["s"],v["t"]
    r=s/t;D=r*r-6*r+1
    assert old.live(D)
    forced=t*(-2*r*(r+1))/D
    assert old.A(Fr(795,1000))<forced<old.A(Fr(797,1000))
    assert all(old.live(forced-y)for j,y in enumerate(v["xx"])if j!=4)
    print("fixed scalar fixture: no other singleton lies at the forced fourth clock")
if __name__=="__main__":
    symbolic()
    fixed()
