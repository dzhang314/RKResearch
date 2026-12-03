#!/usr/bin/env python3
"""Scalar identities for the actual late q-first recurrence (not the finite projection)."""
from sympy import Rational, cancel, diff, expand, integrate, symbols

X,z,r,V,W,M,tau,delta,a = symbols("X z r V W M tau delta a")
P=3*z*z-15*z+20
S5=-(X*(z-2)**2+z*z-7*z+12)/P
L=X+3*S5+1
D=S5+(3+z+r)/5
K=X*(X-2)*(X-z)
Er=(X-1)*K
E1=(X-r)*K
E=(X-r)*Er
Br=integrate(expand(Er),X)
B1=integrate(expand(X*Er),X)
Bstar=B1+(5*S5+3+z)*Br
C=z+2+(1-V/r)/(5*(r-1))-3*(3+z+r)/5
Gamma=(V+r*r*(r-2))/(r*(r-1))
N=(-E1+(V/r)*Er)/(r-1)
PS=-K*diff(K,X)-5*C*Er
W0=-X**3*(3*X*X-15*X+20)/12


def eq(a,b):
    assert cancel(a-b)==0


eq(Gamma,2*z-2*r-5*C)
eq(N-3*E,PS)
eq(N.subs(X,1),z-1)
eq(N.subs(X,r),V*(r-2)*(r-z))
eq(N.subs(X,2),0)
eq(N.subs(X,z),0)
eq(N.subs(X,0),0)
ell_1=E1/((1-r)*(z-1))
ell_r=Er/(r*(r-1)*(r-2)*(r-z))
eq((1-z)*ell_1/4+(r-2)*(r-z)*(V+5*r*r*(r-2)/4)*ell_r,
   -N/4+5*Gamma*Er/4)
eq(D*(M+5*Br)+B1-r*Br,D*M+Bstar)

Aw=-X**4*(X*X-6*X+10)/24+(S5/2-Rational(1,2)-L)*(M+5*Br)-Gamma*M/4
eq(Aw,(r-X)*M-5*(D*M+Bstar)/2+5*(C*M-K*K/2)/4)
corr=W-W0-5*Gamma*Er/4
eq(corr-5*E/2+5*PS/4,W-5*Br-5*E)
eq(corr+5*PS/4,W-5*Br-5*E/2)
eq((S5/2-Rational(1,2)-L).subs(X,1)-Gamma/4-5*C/4,
   r-1-5*D.subs(X,1)/2)

# Substitute the actual charge definition into the coefficient at the pole;
# no division by the resulting affine coefficient is used at clean11.
de=(PS-tau*(M-5*E))/E
probe=C-(X-r)*tau-delta*D
eq(probe.subs(X,1).subs(delta,de)*E,
   (C-(1+5*D.subs(X,1)-r)*tau)*E-D.subs(X,1)*(PS-tau*M))
print("all q-first late original grade-six and pole scalar identities passed")
