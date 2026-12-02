#!/usr/bin/env python3
"""The fixed polynomial ranks and two exact physical-row identities."""
import sympy as s
x,z=s.symbols("X z")
F=s.Rational
G=[x**3*(x-1)**2,x**4*(x-1)**2,x**3*(x-1)**2*(x-F(4,7))]
be=[F(1,3),F(2,7),F(3,8)]
J=lambda r:s.integrate(r,x)
ell=lambda r:s.integrate(r,(x,0,1))
def pt(p):
    return s.Poly(s.cancel(p),x)
def coeff(p,d):return pt(p).nth(d)
def col(p):return [coeff(p,j) for j in range(7)]
def ph(p):return s.expand(sum(i*j for i,j in zip(col(p),[0,35,14,F(63,10),F(14,5),1,0])))
for i,(g,beta) in enumerate(zip(G,be)):
    P=s.diff(g,x,2)
    Q=(1-beta)*x*P+beta*(s.degree(g,x)-1)*s.diff(g,x)
    W=[P,Q,x*P,x*Q]
    M=s.Matrix.hstack(*(s.Matrix(col(p)) for p in W))
    assert M.rank()==4
    y=s.Matrix(col(J(P)))
    zz=s.Matrix(col(J(Q)))
    assert M.row_join(y).row_join(zz).rank()==4
    assert ell(P)==ell(Q)==0
    if i==0:
        assert max(s.degree(p,x) for p in W)==5
        assert s.degree(x*Q,x)==5 and M[5:7,:].rank()==1
    elif i==1:
        assert all(coeff(p,0)==coeff(p,1)==0 for p in W)
    else:
        assert all(ph(p)==0 for p in W)
        R=s.cancel((P.subs(x,z)*Q-Q.subs(x,z)*P)/(x-z))
        assert s.factor(ell(R))==9*z/98
        assert s.expand(ph(R)-42*(7-8*z)*ell(R))==0
        assert s.expand(ph(J(R))-42*(z-1)*(4*z-3)*ell(R))==0
        for H in [P/x,Q/x,P,Q]:
            assert s.expand(ph(H)-294*ell(H)+126*coeff(H,0))==0
            assert s.expand(ph(J(H))-126*ell(H))==0

w,h=s.symbols("w h")
assert s.expand(42*(7*w*(1-z)-4*((1-z*z)*w-h))
                -42*(z-1)*(4*z-3)*w-168*h)==0
print("all three W ranks and primitive transports, both exact dual identities")
print("zero clock on four fixed basis vectors, paid physical row expansion")
