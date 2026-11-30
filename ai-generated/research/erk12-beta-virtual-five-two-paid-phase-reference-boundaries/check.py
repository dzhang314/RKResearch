"""Exact scalar bridge and support-rank checks for the reference boundaries."""
import sympy as s
from math import prod
X=s.Symbol('X');q=s.Rational
e,x,z=q(1,2),q(3,20),q(51,100)
F=X-z
J=X**4-2*X**3+q(14,11)*X**2-q(3,11)*X+q(1,66)
H=X*J;R=(X-e)*H
assert s.integrate(R,(X,0,1))/R.subs(X,1)==q(1,42)
assert all(s.integrate((1-X)*X**j*R,(X,0,1))==0 for j in range(5))
h=H.subs(X,z)
assert h
jets=s.Matrix([[p.subs(X,z)for p in (F*H,H**2)],
                [s.diff(p,X).subs(X,z)for p in (F*H,H**2)]])
assert jets.det()==-h**3
for m in (10,11):
    f=[F**2*X**j for j in range(m+1)]+[F*H,H**2]
    A=[[s.Poly(p,X).nth(j)for p in f]for j in range(m+3)]
    assert s.Matrix(A).det()
# The rank situation is size-driven. This independent exact sample checks
# both barycentric formula conventions on six distinct labeled atoms.
cs=list(map(q,[0,e,q(1,7),q(2,7),q(5,7),q(6,7)]))
N=[prod(a-b for j,b in enumerate(cs)if i!=j)for i,a in enumerate(cs)]
w=[1/a for a in N];a,b=s.symbols('a b')
E4=s.Matrix([[c**j for c in cs]for j in range(4)])
E5=s.Matrix([[c**j for c in cs]for j in range(5)])
assert E4.rank()==4 and E5.rank()==5
assert E4*s.Matrix([(a+b*c)*u for c,u in zip(cs,w,strict=True)])==s.zeros(4,1)
assert E5*s.Matrix(w)==s.zeros(5,1) and all(w)
P=prod(X-c for c in cs)
assert s.cancel(sum((a+b*c)*u/(c-X)for c,u in zip(cs,w,strict=True))+(a+b*X)/P)==0
assert all(s.cancel(f.subs(X,z))==k for f,k in [(J,J.subs(X,z)),(F*(X-x)*(a+b*X),0)])
print('Exact ordinary endpoint reserve, independent two-pole jets, six-atom numerator and support-rank checks passed.')
