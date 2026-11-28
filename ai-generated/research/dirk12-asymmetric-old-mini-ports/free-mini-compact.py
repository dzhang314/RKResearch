#!/usr/bin/env python3
import sympy as S
a,t,s,z,d,v=S.symbols('a t s z d v')
M= (2*v**3-3*(a+d+1)*v*v+5*(a*d+a+d)*v-10*a*d)*(a-v)*(d-v)
C= (-3*v*v+5*(d+1)*v-10*d)*(d-v)
D= (-3*v*v+5*(a+1)*v-10*a)*(a-v)
def row(x):return [S.expand(p.subs(v,x)) for p in (M,C,D)]
j=S.Matrix([row(1),row(t),row(s)])
E=S.expand(j.det())
p=S.Poly(E,d)
dnum=3-5*a;dden=5-10*a
F=S.expand(sum(c*dnum**k*dden**(p.degree()-k) for (k,),c in p.terms()))
print(S.factor(F),flush=True)
X=S.Symbol('X')
def J(F,z):
  p=S.Poly(F,X)
  return sum(c*z**(k+1)/(k+1) for (k,),c in p.terms())
print(S.factor(J(X*(X-1)*(X-t)*(X-s)*(X-z),z)),flush=True)
