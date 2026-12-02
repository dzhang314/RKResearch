#!/usr/bin/env python3
"""Fixed anchored rank five, true primitive identity, and both raw equations."""
import sympy as s
x,d,e,t,a,b=s.symbols('X d e t a b')
G=x**3*(x-1)**3
U,V=s.diff(G,x,2),s.diff(G,x)
J=lambda p:s.integrate(p,x)
ell=lambda p:s.integrate(p,(x,0,1))
assert all(p.subs(x,0)==p.subs(x,1)==ell(p)==0 for p in [U,V,x*U])
vec=lambda p:s.Matrix([s.Poly(p,x).nth(i) for i in range(7)])
assert s.Matrix.hstack(*map(vec,[U,V,x*U])).rank()==3
assert s.Matrix.hstack(*map(vec,[U,V,x*U,x*V,x*x*U,G])).rank()==5
assert s.expand(J(x*U)-x*V+G)==0
assert s.expand(-2*V+x*U+4*x*V-x*x*U+6*G)==0
N=s.Matrix([[0,0],[t,0]])
D=s.diag(d,e)
T=s.Matrix([a,b])
vv=N*T
gg=N*vv
jj=s.simplify(N*D*T-D*vv+gg)
assert jj==s.Matrix([0,a*t*(d-e)])
qq=s.simplify(-2*vv+D*T+4*D*vv-D*D*T+6*gg)
assert all(s.expand(p)==0 for p in qq-s.Matrix([(d-d*d)*a,(4*e-2)*t*a+(e-e*e)*b]))
assert s.expand(s.rem(qq[1].subs(e,d),d*d-d,d)-(4*d-2)*t*a)==0
assert (4*d-2).subs(d,0)==-2 and (4*d-2).subs(d,1)==2
print('rank 3 S_0, rank 5 marked/primitive W_0, exact two raw-coordinate contradictions')
