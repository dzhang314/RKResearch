#!/usr/bin/env python3
"""Exact fourth clock and fifth-cap antecedent algebra with no pole division."""
import sys
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
if direct:
    from direct_poly import var,equiv
    x,T=var(1),var(2)
else:
    import sympy as S
    x,T=S.symbols("x T")
    def equiv(a,b,modquad=False):
        p=S.together(a-b).as_numer_denom()[0]
        return not S.rem(p,x*x-3*x+1,x) if modquad else S.expand(p)==0
q=x*x-4*x+1
d=5*x*x-14*x+5
y=-x*(x+1)/q
def phi(t): return (6*(1-x)**2*t-x*(1+x))/(5*(1-2*x)*(2-x))
def J3(t): return t**4/4-(1+x)*t**3/3+x*t*t/2
e1=1+x+y; e2=x+y+x*y; e3=x*y
def J4(t): return t**5/5-e1*t**4/4+e2*t**3/3-e3*t*t/2
def J4x(t): return t**6/6-e1*t**5/5+e2*t**4/4-e3*t**3/3
def psi(t):
    num=(5*t*t*x**4-30*t*t*x**3+50*t*t*x*x-30*t*t*x+5*t*t
         +6*t*x**4-6*t*x**3-6*t*x*x+6*t*x-x**4-2*x**3-x*x)
    return 2*num/(5*q*d)
for u in (T**0,x,y):
    assert equiv(psi(u)*J3(u),J4x(u))
assert equiv(J3(y),x**3*(x-2)*(x+1)**2*(2*x-1)*d/(12*q**4))
l=(x-1)**2*q*T+x*(x-2)*(x+1)*(2*x-1)
factor=-T*T*(x-T)*(T-1)*(q*T+x*(x+1))**2*l/(5*(x-2)*(2*x-1)*q*q*d)
assert equiv((phi(T)-y)*J4x(T)-psi(T)*J4(T),factor)
u=-x*(x-2)*(x+1)*(2*x-1)/((x-1)**2*q)
assert equiv(u,y,True)
star=-x*(x+1)*(3*x*x-7*x+3)/(2*(x-1)**2*q)
assert equiv(phi(star),y)
assert equiv(phi(T)-y,6*(x-1)**2*(T-star)/(5*(1-2*x)*(2-x)))
print("Three exact degree-two interpolation reads, undivided fourth-clock factorization, both golden embeddings, and unique intermediate affine root.")
