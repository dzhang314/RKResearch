#!/usr/bin/env python3
"""Unsplit first quiet and pure-suffix polynomial arithmetic."""
from sympy import Matrix, Poly, QQ, Rational as Q, factor, symbols

t,s,d=symbols("t sigma d")
K=QQ.frac_field(s)
p=lambda x:Poly(x,t,domain=K)
X=p(t)
A=p(t**3-s*t**2+Q(6,5)*(s-1)*t-(3*s-4)/10)
P=X*A
E=P.integrate()
T=(X*P).integrate()
F=T-X*E
red=[q.rem(A) for q in [E.exquo(X),E,F.exquo(X)]]
M=Matrix([[q.nth(i)for q in red]for i in range(3)])
assert factor(M.det())==-(s-2)**2*(3*s-4)**2*(7*s-12)/12000000
assert A.eval(0)==(4-3*s)/10 and A.eval(1)==(2-s)/10

L=QQ.frac_field(d)
q=lambda e:Poly(e,t,domain=L)
X=q(t)
P=q(P.as_expr().subs(s,Q(12,7)))
E=P.integrate()
T=(X*P).integrate()
def I(f):return f.integrate().eval(1)
assert I(P)==I(X*P)==I(X*X*P)==0
D=q(d*(t-1))
k=L.convert(Q(1,5)-d)
C5=(E-D*P).mul_ground(L.one/k)
J=C5.integrate()
assert I(C5)==I(X*C5)==0
assert J.mul_ground(k)==q(t+d)*E-q(1+d)*T
G=((T-E)*C5-q(t-1)*P*J).mul_ground(k)
assert G==(T-E)*E+q(t-1)*P*(T-X*E)
assert G==q(-2*t**4*(t-1)**4*(7*t*t-7*t+2)/3675)
assert q(7*t*t-7*t+2)==q(7*(t-Q(1,2))**2+Q(1,4))
print("co-site first quiet quotient: Radau quartic, degree-six predecessor moments")
print("original undivided pure-suffix obstruction: -2 t^4 (t-1)^4 (7t^2-7t+2)/3675")
