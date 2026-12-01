#!/usr/bin/env python3
"""Exact origin split determinant, early cubic probe, and late true Af gate."""
from sympy import Matrix, Poly, QQ, Rational as Q, cancel, factor, symbols

t,s,y,r,z,v,S,V=symbols("t sigma y r z v S V")
K=QQ.frac_field(s)
p=lambda a:Poly(a,t,domain=K)
X=p(t)
A=p(t**3-s*t**2+Q(6,5)*(s-1)*t-(3*s-4)/10)
C4=X*A
C5=(X-p(1))*C4
H=C4.integrate()-C5.mul_ground(K.convert(Q(1,5)))
h=H.exquo(X)
assert C4.integrate().eval(1)==(X*C4).integrate().eval(1)==0
assert A.eval(0)==(4-3*s)/10 and A.eval(1)==(2-s)/10
assert H.eval(0)==H.eval(1)==0 and H.degree()<=4
def det(cols,mod):
    W=[col.rem(mod) for col in cols]
    return factor(Matrix([[g.nth(i) for g in W] for i in range(3)]).det())
assert det([h,H,H.integrate().exquo(X)],A)==(s-2)**2*(3*s-4)**2*(7*s-12)/10000000

p=lambda a:Poly(a,t,domain=QQ)
P=p(t*(t-1)*(t*t-t+Q(1,5)))
AA=p(A.as_expr().subs(s,Q(12,7)))
assert p(H.as_expr().subs(s,Q(12,7)))==P.mul_ground(QQ.convert(Q(4,35)))
U=p(-t*(15*t*t-20*t+6)/20)
assert U.eval(0)==0 and not (P.exquo(p(t))-U).rem(AA)
assert det([U,p(t)*U,U.integrate()],AA)==Q(1,49000)

K2=QQ.frac_field(r,z)
p2=lambda a:Poly(a,t,domain=K2)
J3=p2(t*(t-r)*(t-z)).integrate()
B=cancel((J3.eval(r)*P.eval(z)-J3.eval(z)*P.eval(r))/(r*z*(r-z)))
S1=(S*S-10*S*V*V-6*S*V+30*V*V-3*V)/60
assert cancel(B-S1.subs({S:r+z,V:r*z}))==0
G=cancel(102900*v*v*S1.subs({S:Q(12,7)-v,V:Q(4,35)/v}))
H0=p(49*t*t-56*t+8)
assert p(G.subs(v,t)).rem(AA)==H0.mul_ground(QQ.convert(-6))
assert p(1225*t/8-Q(385,4))*AA+p(-25*t*t/8+15*t/4-Q(5,4))*H0==p(1)

K3=QQ.frac_field(y)
p3=lambda e:Poly(e,t,domain=K3)
L=p3(t*(t-y)*(t*t-y*t+y*y/5))
assert L.integrate().eval(y)==(p3(t)*L).integrate().eval(y)==0
assert L.integrate()==p3(t*t*(t-y)**2*(2*t-y)/10)
print("origin-split separated predecessor determinant forces sigma=12/7")
print("early origin cubic contact: nonzero Bezout; late origin actual Af: determinant 1/49000")
print("co-site quiet: exact Lobatto primitive, nonzero at both interior leaders")
