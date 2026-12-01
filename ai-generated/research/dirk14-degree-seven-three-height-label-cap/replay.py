"""Exact scalar moments in the three-height-label old decoder obstruction."""
from sympy import Rational, Matrix, Poly, expand, symbols
t,u,v,q=symbols("t u v q")
J=lambda p:Poly(p,t).integrate().as_expr()
C=t*(t-u)*(t-v)
F=[J(C),J(t*C)]
M=Matrix([[f.subs(t,x)for f in F]for x in (u,v)])
assert expand(M.det()-u**3*v**3*(u-v)**3/120)==0
print("Two literal h-zero rows cannot share the fixed three-dirty-tap functional: exact cubic/quartic primitive determinant.")

p=t*(q-t)*(t-u)**2
expect=q**3*(3*q*q-10*q*u+10*u*u)/60
assert expand(J(p).subs(t,q)-expect)==0
assert expand(3*q*q-10*q*u+10*u*u-(10*(u-q/2)**2+q*q/2))==0
print("At most one completed dirty pair cannot pay the original oriented degree-four scalar test, regardless of signed weights.")

a,b,c,d=symbols("a b c d")
C=t*(t-a)*(t-b)*(t-c)
F=J(C)
assert Poly(F,t).degree()==5 and Poly(F,t).LC()==Rational(1,5)
assert F.subs(t,0)==F.diff(t).subs(t,0)==0
assert all(expand(F.diff(t).subs(t,x))==0 for x in (a,b,c))
assert Poly(t*t*(t-a)**2*(t-b)**2,t).degree()==6
print("Two independently completed nonzero dirty pairs would give three double roots of a nonzero primitive of degree at most five.")
