#!/usr/bin/env python3
"""Exact contact identities for the genuine signed prefix ladder."""
import sympy as S

x,u,v,f,g=S.symbols("x u v f g")
J=lambda f: S.integrate(f, (x,0,x))
P2=x*(x-2*u/3)
V=x*x*(x-u)/3
P3=x*(x-u)*(x-u/2)
assert S.expand(J(P2)-V)==0
assert S.expand(J(V)-x**3*(3*x-4*u)/36)==0
assert S.expand(J(P3)-x*x*(x-u)**2/4)==0
for j in range(10):
    direct=P2
    for _ in range(j):
        direct=J(direct)
    ladder=2*x**(j+1)*(x-(j+2)*u/3)/S.factorial(j+2)
    assert S.expand(direct-ladder)==0

M=(f*u**4*(v-x)-g*v**3*(3*v-4*u)*(x-u))/(36*(v-u))
alpha=-g*v*v*(v-u)/4
gate=(2*v-u)*f*u**3*(v-x)+(2*u-v)*g*v**3*(x-u)
assert S.cancel(36*(v-u)*(2*v-u)*(M-alpha*(x-u)*2*v/(3*(2*v-u)))-u*gate)==0
assert S.factor(gate.subs(x,u)) == f*u**3*(u-2*v)*(u-v)

fp=g*v*v*(v-u)/(x*x*(x-u))
stationary=f*u**3*(x-u)-g*v*v*((3*u-2*v)*x-4*u*u+3*u*v)
assert S.cancel(36*(v-u)*(x-u)*(M+fp*x**3*(3*x-4*u)/36) -
                (v-x)*u*stationary)==0
print("EXACT signed ladder j=0..9; affine unscored and stationary contacts")
