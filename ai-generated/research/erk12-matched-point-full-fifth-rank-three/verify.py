"""Exact two-boundary squared primitive, retaining the integral-zero branch."""
from sympy import Poly, QQ, diff, expand, factor, integrate, symbols
X,a,b,v=symbols('X a b v')
G=X*(X-a)*(X-a/2)
H=X**2*(X-a)**2*(X-b)**2
def int_at(H,x):return expand(integrate(expand(H),(X,0,x)))
assert int_at(G,a)==0
assert expand(int_at(G,b)-b*b*(b-a)**2/4)==0
assert expand(int_at(X*(X-a),a)+a**3/6)==0
h=diff(H,X)
assert Poly(h,X).degree()==5 and all(h.subs(X,q)==0 for q in (0,a,b))
assert int_at(h,a)==int_at(h,b)==0
assert expand(int_at(h,v)-H.subs(X,v))==0
K=(X-a)**2*(X-b)**2
assert Poly(H,X).exquo(Poly(K,X)).as_expr()==X*X
print('Nonzero contact-integral functional, exact zero-integral h*, and true double-zero primitive at 0, rho and u')
