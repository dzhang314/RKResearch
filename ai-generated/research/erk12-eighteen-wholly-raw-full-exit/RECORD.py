#!/usr/bin/env python3
"""Exact coefficient dual/identity replay for the regular S=0 cases."""
import sympy as s
X,y,b,t,q=s.symbols('X y beta t q')
F=s.Rational
J=lambda p:s.integrate(p,X)
def vec(p):return s.Matrix([s.Poly(s.cancel(p),X).nth(i) for i in range(1,7)])
def val(w,p):return s.factor((s.Matrix(w).T*vec(p))[0])
def bez(U,V):
    U,V=map(s.cancel,[U,V])
    return s.cancel(X*(U.subs(X,y)*V-V.subs(X,y)*U)/(X-y))
def zcheck(P,t0,Z):
    # At the terminal root, exact Z_t lies on the terminal P ray.
    assert s.expand(Z.subs(y,t0)+s.cancel(J(P)/X).subs(X,t0)*P)==0

zprod=lambda n:s.prod(b-k for k in range(2,n+1))
P=X+2*zprod(2)*X**2+zprod(3)*X**3+zprod(4)*X**4/6+zprod(5)*X**5/120
Z=bez((X-t)*P/X,J(P)/X)
zcheck(P,t,Z)
E=[P,X*P,J(P),X*s.diff(P,X)]
r1=[zprod(4)*(b-1)/24,-zprod(4)/15,3*(b-4)*(b-3)/20,-2*(b-4)/5,1,0]
r2=[zprod(5)*(b-1)/180,-zprod(5)/120,(b-5)*(b-4)*(b-3)/60,
    -(b-5)*(b-4)/30,0,1]
for r in [r1,r2]: assert all(val(r,p)==0 for p in E)
assert s.expand(val(r1,J(Z))+zprod(4)*(y-t)*(y-1)**2*((b-5)*y+6)/3600)==0
assert s.expand(val(r2,J(Z))+zprod(5)*(y-t)*(y-1)**2*((b-4)*y+5)/21600)==0

P0=X+q*X**5
Z0=bez((X-1)*P0/X,J(P0)/X)
zcheck(P0,1,Z0)
sub=[P0,X*P0,J(P0),s.cancel(J(P0)/X)]
assert s.Matrix.hstack(*map(vec,sub)).rank()==4
assert s.expand(s.Poly(J(Z0),X).nth(3)+q*y**3*(y-1)/9)==0
assert s.expand(s.Poly(J(Z0),X).nth(4)+q*y**2*(y-1)/12)==0

L=X**3-F(3,4)*X**4+F(3,10)*X**5-F(1,20)*X**6
R=X+q*L
assert s.expand((X-1)*(s.diff(R,X)-1-6*X)-6*R+3*(q+2)*X**2)==0
Z00=bez(R/X,X)
sub=[X,X**2,L,s.diff(L,X)]
r3=[0,0,F(3,10),F(4,5),1,0]
r4=[0,0,F(-1,10),F(-1,5),0,1]
for r in [r3,r4]:assert all(val(r,p)==0 for p in sub)
assert s.expand(val(r3,J(Z00))-q*y*(y-2)*(y-1)**2/200)==0
assert s.expand(val(r4,J(Z00))+q*y*(y-1)**2*(2*y-5)/1200)==0
print('exact duals for nonzero two clocks, zero second clock, and zero latest clock')
