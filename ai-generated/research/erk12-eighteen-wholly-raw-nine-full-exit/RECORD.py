#!/usr/bin/env python3
"""Exact three-trace identities, coordinate comparisons, and the terminal minor."""
import sympy as s
X,d,e,f,t,vv,uu,a,b,c=s.symbols('X d e f t s u a b c')
G=X**3*(X-1)**3
U,V=s.diff(G,X,2),s.diff(G,X)
J=lambda p:s.integrate(p,X)
S=[X**k-s.Rational(2,k+1)*X for k in range(2,6)]
columns=[(X-1)*p for p in S]+[V]
assert all(p.subs(X,0)==p.subs(X,1)==0 for p in columns)
M=s.Matrix([[s.Poly(p,X).nth(i) for p in columns] for i in range(1,6)])
assert M.det()==s.Rational(1,10)
assert s.expand(J(X*U)-X*V+G)==0
assert s.expand(-2*V+X*U+4*X*V-X*X*U+6*G)==0
N=s.Matrix([[0,0,0],[t,0,0],[vv,uu,0]])
D=s.diag(d,e,f)
I=s.eye(3)
w=s.Matrix([a,b,c])
AA= N*D*w-D*N*w+N*N*w
BB= (4*D-2*I)*N*w+(D-D*D)*w+6*N*N*w
assert s.expand(AA[1]-t*(d-e)*a)==0
assert s.expand(AA[2]-(d-f)*vv*a-(e-f)*uu*b-uu*t*a)==0
assert s.expand(BB[0]-d*(1-d)*a)==0
assert s.expand(BB[1]-(4*e-2)*t*a-e*(1-e)*b)==0
assert s.expand(BB[2]-(4*f-2)*(vv*a+uu*b)-f*(1-f)*c-6*uu*t*a)==0
print('exact three raw-coordinate reductions and unit-fibre minor 1/10')
