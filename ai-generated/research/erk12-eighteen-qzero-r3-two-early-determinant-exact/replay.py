#!/usr/bin/env python3
"""Exact arithmetic guide to the fourth-opening two-cardinal rank test."""
import sympy as S
import functools
import math

s, t, x = S.symbols("s t x")
D = lambda y: 33*y**5-30*y**3+5*y
H = lambda z, y: 33*y**4+33*z*y**3+(33*z**2-30)*y**2+(33*z**3-30*z)*y+33*z**4-30*z**2+5
assert S.expand((x-t)*H(t,x)-D(x)+D(t)) == 0
R = lambda z, y: 330*y**4+(396*z-264)*y**3+(495*z**2-297*z-252)*y**2+(
    660*z**3-330*z**2-402*z+168)*y+990*z**4-330*z**3-735*z**2+201*z+66
# J from the original lower endpoint, centered to -1.
assert S.expand(S.diff((x+1)**2*R(s,x),x)-60*(x+1)*H(s,x)) == 0
U = S.div(R(s,x)-R(t,x),s-t,s)[0]
assert S.expand((s-t)*U-R(s,x)+R(t,x))==0
V = R(t,x)
def rem_x(f):
    return S.Poly(S.rem(f,H(t,x),x),x)
col = [rem_x(a) for a in [U, x*U, V, x*V]]
mat = S.Matrix([[p.nth(k) for p in col] for k in range(4)])
E = S.expand(mat.det(method="domain-ge"))
def div(f):
    q,r = S.div(f,H(t,s),s)
    p,v = S.div(S.expand(r),D(t),t)
    return S.expand(q),S.expand(p),S.expand(v)
def red(f):
    return div(f)[2]
eh,ed,raw=div(E)
con,P=S.Poly(raw,s,t).primitive()
E0=P.as_expr()
assert con==4500
assert S.expand(E-eh*H(t,s)-ed*D(t)-4500*E0)==0
B=[s**i*t**j for i in range(4) for j in range(5)]
def vect(f):
    f=S.Poly(f,s,t)
    return [f.coeff_monomial(b) for b in B]
Lin=S.Matrix.hstack(*(S.Matrix(vect(red(E0*b))) for b in B))
v=Lin.inv()*S.Matrix(vect(S.Integer(1)))
n=math.lcm(*(int(a.q) for a in v))
K=S.expand(sum(int(a*n)*b for a,b in zip(v,B)))
bh,bd,b0=div(E0*K)
assert b0==n
assert S.expand(E0*K-bh*H(t,s)-bd*D(t)-n)==0
assert all(S.Poly(p,s,t).get_domain().is_ZZ for p in [eh,ed,E0,K,bh,bd])
assert n!=0
def lens(a):
    L=S.Poly(a,s,t).coeffs()
    return (len(L), max(len(str(abs(z))) for z in L))
print("normalized determinant, reduction cofactors, inverse, inverse cofactors:",*[lens(a) for a in [E0,eh,ed,K,bh,bd]])
print("unit numerator",n)
print("PASS: exact column degree reductions and off-diagonal polynomial unit identity")


# Check the scale against the literal repository cardinalInput g, which uses
# the 132-scaled ascending synthetic quotient and the original primitive.
g = S.symbols("g")
u = 132*g
factors=[u**4-330*u**3+39600*u**2-2090880*u+45999360,
         u**3-330*u**2+39600*u-2090880,
         u**2-330*u+39600,u-330,1]
J=sum(132**j*c*x**(j+2)/S.Integer(j+2) for j,c in enumerate(factors))
assert S.expand(5*J-11979*(2*x)**2*R(2*g-1,2*x-1))==0
original=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
assert S.expand(8*original-D(2*x-1))==0
print("PASS: center and primitive polynomial match literal repository normalization")
