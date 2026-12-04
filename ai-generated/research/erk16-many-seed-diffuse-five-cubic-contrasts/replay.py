#!/usr/bin/env python3
"""Exact characteristic-zero right-only exclusion for five cubic contrasts."""
from itertools import combinations
from flint import fmpq, fmpq_mpoly_ctx
from sympy import Poly, Rational as Q, cancel, diff, expand, integrate, rem, symbols

Y,a,s = symbols("Y a s")
J2=10*Y**2-12*Y+3
J3=35*Y**3-60*Y**2+30*Y-4
assert [integrate(Y**j*J2,(Y,0,1)) for j in (1,2)]==[0,0]
assert [integrate(Y**j*J3,(Y,0,1)) for j in (1,2)]==[0,0]
I2=integrate(Y*(Y-1)*J2,(Y,0,s))
I3=integrate(Y*(Y-1)*J3,(Y,0,s))
assert expand(I2-s**2*(s-1)**2*(4*s-3)/2)==0
assert expand(I3-s**2*(s-1)**2*(5*s-2)*(7*s-6)/6)==0
assert ((5*s-2)*(7*s-6)).subs(s,Q(3,4))!=0

def jacobi(n):
    P=Poly(cancel(diff(Y**(n+1)*(Y-1)**n,Y,n)/Y),Y).monic().as_expr()
    assert [integrate(Y**(j+1)*P,(Y,0,1)) for j in range(n)]==[0]*n
    return P

p=4*s-3
r=3*p*J3-(5*s-2)*(7*s-6)*J2
Q0=cancel(a**3*r.subs(Y,Y/a)/(105*p))
H=(Y-a)*(Y-s*a)*Q0
FF=fmpq_mpoly_ctx.get(("s","a"))
S,A=FF.gens()
def cv(z):
    return FF.from_dict({e:fmpq(int(c.p),int(c.q)) for e,c in Poly(z,s,a).terms()})
cols=[]
for n in (7,8):
    R=Poly(rem(jacobi(n),H,Y),Y)
    cols.append([cv(cancel(R.nth(i)*p**(n-4))) for i in range(5)])
D=(4*S-3)**3
mins=[]
for i,j in combinations(range(5),2):
    numerator=cols[0][i]*cols[1][j]-cols[1][i]*cols[0][j]
    m,tail=divmod(numerator,D)
    assert not tail
    mins.append(m)
G=None
degrees=[]
for i,j in [(0,1),(0,2),(1,2),(7,8),(7,9),(8,9)]:
    R=mins[i].resultant(mins[j],"a")
    assert R and R.degrees()[1]==0
    degrees.append(R.degrees()[0])
    G=R if G is None else G.gcd(R)
assert degrees==[234,230,221,161,152,140]
assert G==(S-fmpq(3,4))**16
print("Six exact rational resultants:", *degrees)
print("Their monic gcd is (s-3/4)^16, supported only at the forbidden cubic normalization.")
