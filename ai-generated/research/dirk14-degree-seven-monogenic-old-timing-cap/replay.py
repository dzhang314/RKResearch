"""Literal repeated sixth after the earliest live old origin return."""
from sympy import QQ, Poly, Rational as Q, cancel, interpolate, invert, symbols

t,r=symbols("t r")
D=r*r-4*r+1
E=5*r*r-14*r+5
U=r*r-3*r+1
z=-r*(r+1)/D
hr=-r*r*(r-2)/(6*(2*r-1))
hz=-r*r*(r-2)*(r+1)*E/(6*D**3)
C=t*(t-1)*(t-r)*(t-z)
J=lambda f:Poly(f,t).integrate().as_expr()
P=lambda p:Poly(p,r,domain=QQ)
def nu(f):
    return P(cancel(f).as_numer_denom()[0])
for loc,want in ((1,1),(r,r**4),(z,r**4*(r+1)**3*U)):
    a,b=(nu(J(q).subs(t,loc)) for q in (C,t*C))
    assert a.gcd(b).monic()==P(want).monic()
assert P(U).gcd(P(r*(r-1)*(r+1)*(r-2)*(2*r-1)*D*E)).degree()==0
print("Two actual scalar hull primitives exclude old co-sites 1 and r and leave only the true U polar at z.")

PP=interpolate([(0,0),(1,Q(1,6)),(r,r*r*hr),(z,z*z*hz)],t)
q=cancel(J((t-z)*PP).subs(t,z))
num,den=q.as_numer_denom()
assert P(den).gcd(P(U)).degree()==0
v=P(num*invert(den,U,r)).rem(P(U))
assert v==P(35*r/72-Q(5,24))
assert v.gcd(P(U)).degree()==0
assert P(U).discriminant()==5
print("The doubly clocked true h mark fails at the last repeated z in both real polar embeddings.")
