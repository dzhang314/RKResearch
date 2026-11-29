#!/usr/bin/env python3
"""Exact rational projection, including the singular quadratic-degree and Hankel cases."""
from functools import reduce
import sympy as S

x,s,w,A=S.symbols("x s w A")
def g(x): return (w-4)*x**2+6*x-2*w
def prim(f):
    return S.Poly(f,s,w,domain=S.QQ).clear_denoms()[1].primitive()[1].as_expr()
def monic(f,var):
    return S.Poly(f,var,domain=S.QQ).monic().as_expr()
# x has been divided by s inside these integrals; scalar powers of nonzero s are suppressed.
Z=S.Poly((s*x-2)*(s*x-w)*g(s*x),x)
U=[S.expand(sum(c/S.Integer(i+j+2)/(i+j+3) for (i,),c in Z.terms())) for j in range(4)]
R=S.cancel(12*S.integrate((s-x)*g(x),(x,A,s))/(s-A)**2)
assert S.expand(R-(3*A**2*w-12*A**2+2*A*s*w-8*A*s+24*A+s**2*w-4*s**2+12*s-12*w))==0
F=prim(U[0]*U[2]-U[1]**2)
L=prim(U[0]*U[3]-U[1]*U[2])
L2=prim(U[1]*U[3]-U[2]**2)
V=prim(S.cancel(U[0]**2*R.subs(A,s*U[1]/U[0])))
# Every finite common (s,w) annuls both Sylvester determinants, even where a leading
# coefficient drops. We do not use the converse.
D=75*s**10-2450*s**9+36260*s**8-318955*s**7+1832292*s**6-7108528*s**5+18624704*s**4-32093824*s**3+34256096*s**2-19976320*s+4609920
gcd=reduce(S.gcd,(S.resultant(F,k,w) for k in (L,V)))
assert monic(gcd,s)==monic(s**16*(s-2)*D,s)
at2=reduce(S.gcd,(k.subs(s,2) for k in (F,L,L2,V)))
assert monic(at2,w)==w-1
# This *specific linear combination in the ideal* is nonzero linear on all D roots.
# The penultimate subresultant is a polynomial combination of F and L over Q[s,w].
def rem(v):
    return S.Poly(v,s,domain=S.QQ).rem(S.Poly(D,s,domain=S.QQ)).as_expr()
subs=S.subresultants(F,L,w)
T=S.Poly.from_dict({i:rem(v) for i,v in S.Poly(subs[-2],w).terms()},w)
assert T.degree()==1
assert S.gcd(T.nth(1),D)==1
W=rem(-T.nth(0)*S.invert(T.nth(1),D,s))
def evMod(f):
    v=0
    for c in S.Poly(f,w).all_coeffs(): v=rem(v*W+c)
    return v
assert evMod(U[0])==0
print("degrees in w (F,L,L2,V):", [S.degree(f,w) for f in (F,L,L2,V)])
print("QQ resultant gcd: s^16*(s-2)*D10 up to nonzero rational scalar")
print("s=2 fibre gcd w-1; D10 linear subresultant leading coefficient a unit; U0 remainder zero")
