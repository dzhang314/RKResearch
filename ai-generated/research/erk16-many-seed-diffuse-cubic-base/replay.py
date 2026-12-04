#!/usr/bin/env python3
"""Exact degree-two compensated stops and contrast-hull rank checks."""
from itertools import combinations
from sympy import Matrix, Poly, Rational as Q, cancel, diff, expand, gcd_list, integrate, prod, rem, symbols

x,z,a,u=symbols("x z a u")
R=x**2-Q(6,5)*a*x+Q(3,10)*a**2
L=(1-x)**2-Q(6,5)*(1-u)*(1-x)+Q(3,10)*(1-u)**2
right = 10*x**2-12*x+3
assert [integrate(x**j*right,(x,0,1)) for j in (1,2)] == [0,0]
assert expand(R-L).coeff(x,1) == Q(4,5)-Q(6,5)*a+Q(6,5)*u
assert expand((R-L).subs({a:u+Q(2,3),x:0})) == Q(1,30)-u/5
assert expand(R.subs(a,Q(5,6))) == x**2-x+Q(5,24)
cut=integrate(x*(x-1)*right,(x,0,z))
assert expand(cut-z**2*(z-1)**2*(4*z-3)/2) == 0
G=prod(x-s for s in [Q(1,6),Q(3,8),Q(5,8),Q(5,6)])
Q0=x**2-x+Q(5,24)
expected=[
 Q(756551,269684519731200),
 Q(-597887,3436970475371102208000),
 Q(-69902858458141,2591385196268033977510145864761344000)]
dets=[]
for v in (5,6,7):
    k=v-3
    M=Matrix(k,k,lambda i,j: integrate(x**(i+j+1)*G*Q0,(x,0,1)))
    dets.append(M.det())
assert dets == expected
print("Exact normalized stop identities and three rational contrast-hull determinants passed.")

def jacobi(n):
    p=Poly(cancel(diff(x**(n+1)*(x-1)**n,x,n)/x),x).monic()
    assert [integrate(x**(j+1)*p.as_expr(),(x,0,1))
            for j in range(n)] == [0]*n
    return p.as_expr()

D=(x-a)*(x-Q(3,4)*a)*R
for v,k in [(5,1),(6,3)]:
    cols=[Poly(rem(jacobi(n),D,x),x) for n in range(12-v,v+3)]
    assert len(cols)==k
    M=Matrix(4,k,lambda i,j: cols[j].nth(i))
    minors=[M[list(I),:].det().expand() for I in combinations(range(4),k)]
    assert gcd_list(minors)==1
print("The five- and six-clock exact right-only maximal-minor gcds are both 1.")
