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


from sympy import gcd_list
def beta(n):
    W=Y*(Y-1)
    P=Poly(cancel(diff(W**(n+1),Y,n)/W),Y).monic().as_expr()
    assert [integrate(Y*(1-Y)*Y**j*P,(Y,0,1)) for j in range(n)]==[0]*n
    return P
p=4*s-3
Q0=cancel(a**3*(3*p*J3-(5*s-2)*(7*s-6)*J2).subs(Y,Y/a)/(105*p))
for ea,side,goal in [(1,"a", (s-Q(3,4))**7),(1/s,"b",s**6*(s-Q(3,4))**7)]:
    D=(Y-(s if side=="a" else ea))*cancel(Q0.subs(a,ea))
    cols=[]
    for n in (6,7,8):
        R=Poly(rem(beta(n),D,Y),Y)
        cols.append([Poly(cancel(R.nth(i)*p**(n-3)*(s**n if side=="b" else 1)),s).as_expr()
                     for i in range(4)])
    def det(i,j,k):
        return (cols[0][i]*(cols[1][j]*cols[2][k]-cols[2][j]*cols[1][k])
              + cols[1][i]*(cols[2][j]*cols[0][k]-cols[0][j]*cols[2][k])
              + cols[2][i]*(cols[0][j]*cols[1][k]-cols[1][j]*cols[0][k]))
    minors=[expand(det(i,j,k)) for i,j,k in combinations(range(4),3)]
    assert Poly(gcd_list(minors),s,domain="QQ").monic()==Poly(goal,s,domain="QQ")
    print("Exact unit endpoint",side,"maximal-minor gcd:", "s^6(s-3/4)^7." if side=="b" else "(s-3/4)^7.")
