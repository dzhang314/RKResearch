"""Cleared generic identities in the uniform pure-row degree proof."""
import sympy as S
X,t,z,rho,f1,f0,l0,l1,S2,S1,S0=S.symbols("X t z rho f1 f0 l0 l1 S2 S1 S0")
F=X**3+t*X**2+f1*X+f0
L=l0+l1*X
N=l0**3-t*l0*l0*l1+f1*l0*l1*l1-f0*l1**3
Ar=X**2+(t+rho)*X+f1+t*rho+rho*rho
Al=l1*l1*X**2+(t*l1*l1-l0*l1)*X+l0*l0-t*l0*l1+f1*l1*l1
assert S.expand((X-rho)*Ar-F+F.subs(X,rho))==0
assert S.expand(L*Al-l1**3*F-N)==0

s=1-z*X
Q1=s-3-z*t
Q0=s*s-(3+z*t)*s+3+2*z*t+z*z*f1
assert S.expand(Q1+2+z*(X+t))==0
assert S.expand(Q0-(1+z*(X+t)+z*z*(X*X+t*X+f1)))==0
k=l0-rho*l1
d4=t*l1+k
d3=t*k+f1*l1-rho*l0
Nif=(S2*f1+S1*t+S0)*l1*l1-(S2*t+S1)*d4*l1+S2*(d4*d4-d3*l1)
assert S.expand(Nif-(S0*l1*l1-S1*k*l1+S2*(k*k+rho*l0*l1)))==0
print("universal inverse numerators, cardinal coefficient shape, and degree drop at infinity verified")
