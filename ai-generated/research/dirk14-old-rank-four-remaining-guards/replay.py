"""Exact absent label and two nominally-clean proportionality calculations."""
from sympy import Poly, QQ, Rational as Q, cancel, symbols
u,l,X,y,z=symbols("u l X y z")
K=QQ.frac_field(u,l)
def P(x): return Poly(x,X,domain=K)
J=lambda p:p.integrate()
x=P(X)
p0=P(X*(X**2-3*X+3)); U=P(u+l*X); beta=Q(1,4)-l
M4=(J(p0)-p0*U).mul_ground(1/beta)
L=(x-1)*M4.exquo(x)
M=x*L
alpha=beta/(u+l)
p=p0+M4.mul_ground(alpha)
H=p-L.mul_ground(alpha)
Hi=H.invert(L)
s=(J(x*H)*Hi).rem(L)
tm=(-J(M)*Hi).rem(L)
assert s.degree()<=2
assert cancel(s.nth(0)+u*(4*u+1)/(5*(u+l)))==0
assert cancel(tm.nth(0)-2*u*(4*l+24*u+5)/(15*(4*l-1)))==0
assert cancel((4*l+24*u+5).subs(u,-Q(1,4))-(4*l-1))==0
assert cancel(M4.nth(1)+p0.nth(1)*u/beta)==0
print("two true dirty-origin reads force the forbidden beta=0 branch")

# An algebraic check of the interval barycenter argument for
# arbitrary distinct nonzero labels.
M3=Poly(X*(X-y)*(X-z),X)
F=J(M3).as_expr();G=J(Poly(X*M3.as_expr(),X)).as_expr()
det=F.subs(X,y)*G.subs(X,z)-F.subs(X,z)*G.subs(X,y)
from sympy import factor
assert cancel(det-y**3*z**3*(y-z)**3/120)==0
print("two raw nominal-clean residual functionals have a nonzero moment determinant")
