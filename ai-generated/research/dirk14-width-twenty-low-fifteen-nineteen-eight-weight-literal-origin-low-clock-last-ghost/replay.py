#!/usr/bin/env python3
"""Exact polynomial identities for the low-clock fourth exterior ghost."""
import sympy as s

x,S,p,delta,tau=s.symbols("x S p delta tau")
D0=2*S**2-9*p
Q=x*(x*x-S*x+p)
J=s.integrate(Q,x)
V=s.integrate((x+S)*Q,x)
U=(-S*p*x+(S*S-3*p)*x*x)/12
F=-S*p*x*x/24+(S*S-3*p)*x**3/36
w=(2*S*(5*S*S-23*p)+6*(S*S-4*p)*x)/(5*D0)
z=(S*(S*S-3*p)+3*(S*S-6*p)*x)/(6*D0)
M=x*x-S*x+p
assert s.rem(U+J,Q,x)==0
assert s.cancel(s.rem(-V+w*J,M,x))==0
assert s.cancel(s.rem(F+z*J,M,x))==0
print("Exact low-clock primitive and two affine-ratio identities.")

# No incoming tap from the first proper retained row.
u=delta*Q-J
v=delta*(x+S)*Q-V
E1=s.cancel(60*D0*(v-w*u))
E2=s.cancel(72*D0*(F+delta*(u-U)-z*u))
coeff1=s.Poly(E1,delta)
coeff2=s.Poly(E2,delta)
assert coeff1.degree()==1 and coeff2.degree()==2
a,b=coeff1.all_coeffs()
c,d,e=coeff2.all_coeffs()
test=s.expand(c*b*b-d*a*b+e*a*a)
goal=2592*D0*x**5*M**3*(x*(6*p-S*S)-S*p)**2
assert s.expand(test-goal)==0
star=S*p/(6*p-S*S)
goal=36*S**2*delta*p**3*D0*(4*p-S*S)*(5*p-S*S)/(6*p-S*S)**4
assert s.cancel(E1.subs(x,star)-goal)==0
assert s.cancel(E2.subs({x:S,p:S*S/5})-72*S**5*delta**2/25)==0
print("Zero-tap cross product and both actual diagonal branches.")

# The interposed two-clock prefix has r=1, so S=6/5, p=3/10.
u=delta*Q-J+tau*Q.subs(x,1)
v=delta*(x+S)*Q-V+tau*(1+S)*Q.subs(x,1)
sub={S:s.Rational(6,5),p:s.Rational(3,10)}
G1=s.expand((v-w*u).subs(sub))
G2=s.expand((F-tau*U.subs(x,1)+delta*(u-U)-z*u).subs(sub))
a,b=s.Poly(G1,tau).all_coeffs()
c,d=s.Poly(G2,tau).all_coeffs()
P=x*x-4*x*delta-x-5*delta**2+2*delta
assert s.expand(a*d-c*b-x*(x-1)*(10*x*x-12*x+3)*P/500)==0
assert s.expand(s.discriminant(P,delta)-4*(9*x*x-9*x+1))==0
print("Interposed tap cross product and quadratic discriminant.")
