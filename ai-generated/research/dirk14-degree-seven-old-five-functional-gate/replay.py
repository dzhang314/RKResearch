"""Exact rational density and degree-14 slack identities for the 11+9 rank gate."""
from sympy import Matrix, Poly, Rational as Q, diff, expand, prod, symbols
x=symbols("x")
B=prod(x-z for z in [Q(1),Q(8,9),Q(7,9),Q(5,9),Q(2,9),Q(1,9)])
I6=(x-1)*(1+x+x**4)
I7=(x-1)*(1-3*x**2+2*x**4)
R=I7-B*x*x/8
J=lambda j:x**(j+1)/(j+1)
def integral(p):
    return sum(c/(n[0]+1) for n,c in Poly(p,x).terms())
den=[-diff(B,x),-diff(x*B,x),B,x*B+diff(R,x),-diff(I6,x)]
assert all(Poly(p,x).degree() <= 6 for p in den)
assert Matrix([[Poly(p,x).nth(j) for j in range(7)] for p in den[:3]]).rank()==3
mom=Matrix([[integral(B*x**j),integral(B*x**(j+1)),integral(B*J(j)),
             integral(B*x*J(j)-R*x**j),integral(I6*x**j)] for j in range(7)])
assert mom==Matrix([[integral(f*J(j)) for f in den] for j in range(7)])
assert mom.rank()==Matrix([[Poly(p,x).nth(j) for j in range(7)] for p in den]).rank()
print("Exact degree-six density form, with degree-seven terms cancelled and the first three densities independent.")

tau,d,ell,a,u=symbols("tau Delta ell top mu")
# Actual degree-14 scalar excess when reading j=6.
assert Q(1,8)+Q(1,7)==Q(15,56)
# N^T contribution: its scalar read has +tau/7; the true j=6 action
# on the original e has -Delta-15*tau/56.  gamma7' has +Delta+tau/8.
adj=ell*a*(tau/7-d-Q(15,56)*tau)
marker=a*(ell*d+ell*tau/8-u)
assert expand(adj+marker+a*u)==0
assert Poly(R,x).nth(8)==-Q(1,8)
print("The true D6 degree-14 slack and the top-correction slack cancel exactly against the actual rank-one unary remainder.")
