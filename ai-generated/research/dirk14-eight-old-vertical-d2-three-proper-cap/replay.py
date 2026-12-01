"""Verify the universal two-dimensional pure degree-four determinant."""
from sympy import Rational as Q, expand, integrate, symbols

t,x=symbols("t x")
p=t*(t-1)*(t-Q(1,2))
q=t*(t-1)*(t*t-t+Q(1,5))
J=lambda P,u:integrate(P,(t,0,u))
assert p.subs(t,0)==p.subs(t,1)==q.subs(t,0)==q.subs(t,1)==0
assert J(p,1)==J(q,1)==0 and J(t*(t-1),1)==-Q(1,6)
assert expand(q.subs(t,x)*J(p,x)-p.subs(t,x)*J(q,x)-x**4*(x-1)**4/20)==0
print("Exact common-root determinant for two independent degree-four profiles with a pure anchored first read.")
