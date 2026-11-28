#!/usr/bin/env python3
"""Exact quotient arithmetic for the uniform all-dirty inverse-residual trace."""
from sympy import QQ, Poly, Rational as Q, expand, invert, symbols

x=symbols("x")
P=lambda f: Poly(f,x,domain=QQ)
L3=P(x**3-Q(3,5)*x)
L4=P(x**4-Q(6,7)*x*x+Q(3,35))
L4p=L4.diff()
inv3=invert(L3,L4)
inv4p=invert(L4p,L4)
assert (L3*inv3).rem(L4)==P(1)
assert (L4p*inv4p).rem(L4)==P(1)

def tr(f):
    # Trace of multiplication in Q[x]/L4, not an approximation of its roots.
    return sum((f*P(x**i)).rem(L4).nth(i) for i in range(4))

H=Q(4,175)
plain=tuple(tr(P(x**i)*inv3) for i in range(4))
weighted=tuple(H*tr(P(x**i)*inv3**2*inv4p) for i in range(4))
Aplain=tuple(-tr(P(x**i)*L3.diff()*inv3*inv4p) for i in range(3))
Aweighted=tuple(H*tr(P(x**i).diff()*inv3*inv4p**2
        -P(x**i)*L3.diff()*inv3**2*inv4p**2
        -P(x**i)*L4p.diff()*inv3*inv4p**3) for i in range(3))
assert plain==(0,10,0,10)
assert weighted==(0,Q(10,9),0,Q(5,3))
assert Aplain==(-Q(35,2),0,-Q(35,2))
assert Aweighted==(-Q(35,12),0,-Q(175,36))
print("D3 ordinary / weighted",plain,weighted)
print("A2 ordinary / weighted",Aplain,Aweighted)

A,B,L,M,N=symbols("A B L M N")
S=L*M*M-A*M*N-B*N*N
pol=N*N*(M*(A*A+B*L)+A*B*N)-L*L*M**3+S*(L*M+A*N)
assert expand(pol)==0
print("global rational numerator cancellation exact")

m,rho,mp,mr=symbols("m rho mp mr")
d1=rho*mr-Q(3,5)*m*m*mp
assert expand(10*mp+10*d1/m**2-(4*mp+10*rho*mr/m**2))==0
assert expand(Q(5,3)*mp+Q(10,9)*d1/m**2-(mp+Q(10,9)*rho*mr/m**2))==0
print("F=0 consistency exact")
