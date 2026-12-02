#!/usr/bin/env python3
"""Exact rank/shape replay for all old-mask planes in the one-late exit."""
import sympy as s
x=s.symbols('x'); F=s.Rational
J=lambda p:s.integrate(p,x)
ell=lambda p:s.integrate(p,(x,0,1))
def coords(p,n=7):return s.Matrix([s.Poly(p,x).nth(i) for i in range(n)])
def rank(L):return s.Matrix.hstack(*map(coords,L)).rank()
for a in range(2,5):
    for b in range(1,6-a):
        FF=x**a*(x-1)**b
        P=s.diff(FF,x)
        Q=x*P+FF
        W=[P,Q,x*P,x*Q,J(P),J(Q)]
        assert rank(W)==4
        assert all(s.rem(u,x**(a-1),x)==0 for u in W)
        if a==2 and b<=2:
            assert max(s.degree(u,x) for u in W)<=5 and max(s.degree(u,x) for u in [P,Q])<=4
        if (a,b)==(2,3):
            assert all(s.rem(u,(x-1)**2,x)==0 for u in W)
for G,beta in [(x**3*(x-1)**2,F(1,3)),(x**3*(x-1)**3,F(2,7)),
               (x**4*(x-1)**2,F(2,7)),(x**3*(x-1)**2*(x-F(4,7)),F(3,8))]:
    P=s.diff(G,x,2); Q=(1-beta)*x*P+beta*(s.degree(G,x)-1)*s.diff(G,x)
    W=[P,Q,x*P,x*Q]
    assert rank(W+list(map(J,[P,Q])))==rank(W)==4
    assert all(ell(u)==0 for u in W)
    if G==x**3*(x-1)**3:
        assert all(u.subs(x,1)==0 for u in W)
THREE=[
    [x**3-3*x**2/4,x**4-3*x**2/5,x**5-x**2/2],
    [x**2-2*x/3,x**3-x/2,x**4-2*x/5],
    [x**3-6*x**2/5+3*x/10,x**4-6*x**2/5+2*x/5,x**5-8*x**2/7+3*x/7],
]
for i, SS in enumerate(THREE):
    assert all(ell(u)==0 for u in SS)
    W=SS+[x*u for u in SS]
    assert rank(W+list(map(J,SS)))==rank(W)==5
    for u in W:
        assert s.rem(u,x,x)==0
        if i==0: assert s.rem(u,x*x,x)==0
        if i==1: assert s.degree(u,x)<=5
        if i==2: assert ell(u)==0
print('six generic/four exceptional old planes and all three remaining rank-five model kernels')
