#!/usr/bin/env python3
"""Uniform exact pending-return real vertical birth at the first z."""
from math import prod
from sympy import Poly, Rational as Q, cancel, symbols

Y,r,u=symbols("Y r u")
def cs(f): return cancel(f)
def ev(f,a): return f.subs(Y,a)
def J(f):
    return sum(c*Y**(k[0]+1)/(k[0]+1) for k,c in Poly(f,Y).terms())
def fit(xs,ys):
    return sum((v*prod((Y-b)/(a-b) for b in xs if b!=a) for a,v in zip(xs,ys)),0)

ell=3*(r-1)*(r-2)
hr=r**3/(36*(r-1))
hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
M3=Y*(Y-r)*(Y-u)
P=cs(fit([r,u],[6*(1-r**3)+3*r**5/(10*hr),
                (r+u)*ell+6*ev(M3,1)-ev(J(Y*M3),u)/hu]))
p1=18*(r-1)*(r-u)**2/(5*(2*r-u))
assert not cs(P.diff(Y)-p1)

den=r*r-4*r*u+u*u
z=cs(-r*u*(r+u)/den)
M4=M3*(Y-z)
K=cs(P-(r+u+z)*ell-6*ev(M4,1))
w=cs(-ev(K,0)/K.diff(Y))
wn=(r*u*(r+u)+z*(10*r*r-25*r*u+10*u*u))/(6*(r-u)**2)
assert not cs(w-wn) and not cs(K-p1*(Y-w))
tau=cs(hr/(r*ev(M4.diff(Y),r)))
p=cs(tau*((Y*M4).diff(Y)-5*M4))
assert not cs(ev(p,r)-hr) and not cs(ev(p,u)-hu)
assert not cs(J(p+5*tau*M4)-tau*Y*M4)
c=(6*r*r*u*u*(r-u)**4*(r+u))/(5*den**3)
assert not cs(ev(J(M4),z)+ev(p,z)*ev(K,z)-c*(z-w)**2)
print("Exact slope and signed height-ratio equation with guarded donor pivots.")
print("Original scalar residual is a live rational factor times the square of the excluded helper collision.")
print("At least one of D4 or the original M H response births the pure z vertical already in W9.")
