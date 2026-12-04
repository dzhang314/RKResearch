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


def beta(n):
    W=Y*(Y-1)
    P=Poly(cancel(diff(W**(n+1),Y,n)/W),Y).monic().as_expr()
    assert [integrate(Y*(1-Y)*Y**j*P,(Y,0,1)) for j in range(n)]==[0]*n
    return P
p=4*s-3
Q0=cancel(a**3*(3*p*J3-(5*s-2)*(7*s-6)*J2).subs(Y,Y/a)/(105*p))
H=(Y-a)*(Y-s*a)*Q0
from sympy import quo
F=fmpq_mpoly_ctx.get(("s","a"))
S,A=F.gens()
def cv(z):
    return F.from_dict({e:fmpq(int(c.p),int(c.q)) for e,c in Poly(z,s,a).terms()})
B=[beta(n) for n in (6,7,8)]

def certify(divisor, power, pairs, degs, gcdpower):
    d=Poly(divisor,Y).degree()
    cols=[]
    for n,beta_n in zip((6,7,8),B):
        R=Poly(rem(beta_n,divisor,Y),Y)
        cols.append([cv(cancel(R.nth(i)*p**(n+1-d)))for i in range(d)])
    def det(i,j,k):
        return (cols[0][i]*(cols[1][j]*cols[2][k]-cols[2][j]*cols[1][k])
            +cols[1][i]*(cols[2][j]*cols[0][k]-cols[0][j]*cols[2][k])
            +cols[2][i]*(cols[0][j]*cols[1][k]-cols[1][j]*cols[0][k]))
    mins=[]
    common=None
    removed=(S-fmpq(3,4))**power
    for i,j,k in combinations(range(d),3):
        D=det(i,j,k)
        common=D if common is None else common.gcd(D)
        m,r=divmod(D,removed)
        assert not r
        mins.append(m)
    assert common==removed
    s0=cv(cancel(p*Q0.subs(Y,1)))
    G=None
    got=[]
    for i,j in pairs:
        R=mins[i].resultant(s0 if j is None else mins[j],"a")
        assert R and R.degrees()[1]==0
        got.append(R.degrees()[0])
        G=R if G is None else G.gcd(R)
    assert got==degs
    assert G==(S-fmpq(3,4))**gcdpower
    return got

Hs=(Y-a)*(Y-s*a)*quo(Q0,Y-1,Y)
A=certify(Hs,7,[(i,None)for i in range(4)],[71,69,67,65],5)
B=certify(H,5,[(0,1),(0,2),(1,2),(7,8),(7,9),(8,9)],[344,334,326,260,248,236],16)
print("Seed origin:", *A, "gcd (s-3/4)^5.")
print("Contrast origin:", *B, "gcd (s-3/4)^16.")
