#!/usr/bin/env python3
import sympy as S
x,a,b,u,z=S.symbols("x a b u z")
J=lambda p,z: S.integrate(p,(x,0,z))
q=35*x**3-60*x**2+30*x-4
assert all(J(x**j*q,1)==0 for j in (1,2,3))
Q1=35*z*z-44*z+12
Q2=30*z*z-35*z+8
assert S.expand(6*Q1-7*Q2)==16-19*z
assert Q1.subs(z,S.Rational(16,19)) == S.Rational(-84,361)
assert S.expand(6*J(x*(x-1)*q,z)-z*z*(z-1)**2*Q1)==0
assert S.expand(6*J(x*x*(x-1)*q,z)-z**3*(z-1)**2*Q2)==0
G=S.Matrix(3,3,lambda i,j:S.Rational(1,i+j+2))
assert G.det()==S.Rational(1,43200)
Y,N,T=S.symbols("Y N T",commutative=False)
I=S.Integer(1)
# Composition after suppressing the outer pi; T commutes with Y in application.
K=Y*N-N*Y-N**2
Knew=Y*N*(I-T)-N*(I-T)*Y-N*(I-T)*N*(I-T)
assert S.expand(Knew-K-(-Y*N*T+N*T*Y+N*T*N+N**2*T-N*T*N*T))==0
print("exact two-clean-pivot arithmetic, fixed Gram and noncommutative quotient passed")
