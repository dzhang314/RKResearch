#!/usr/bin/env python3
"""Exact zero-fourth gate and primitive moment differencing."""
from sympy import Matrix, Poly, S, cancel, expand, factor, symbols

p,q,W,Q,z,k,m,n,a,b,w,H,T,mu,delta,lmb = symbols(
    "p q W Q z k m n a b w H T mu delta lmb"
)
V = lambda x: Matrix([x**j for j in range(1,4)])
J = lambda x: Matrix([x**(j+1)/S(j+1) for j in range(1,4)])
D = lambda x: Matrix.hstack(V(1),V(p),J(x)).det()
gate = D(q)-Q*((p-q)*D(1)+(q-1)*D(p)/W)/(p-1)
e1 = p*(p-1)*(p+1)**2*(p+2)*(2*p+1)
e2 = p**4*(p-1)*(p+2)*(2*p+1)
qa = -p-1
qb = -p/(p+1)
assert factor(gate.subs({W:p,Q:q}).subs(q,qa)-e1/3) == 0
assert cancel(gate.subs({W:p**3,Q:q**3}).subs(q,qb)-e2/(2*(p+1)**4)) == 0
assert (qa.subs(p,-2),qa.subs(p,-S(1)/2)) == (1,-S(1)/2)
assert (qb.subs(p,-2),qb.subs(p,-S(1)/2)) == (-2,1)
e = 1+p+qb
assert cancel(1-e+p**2/(p+1)) == 0
assert cancel(p*(1-e)/(p-e)-p**3) == 0
assert cancel(qb*(1-e)/(qb-e)-qb**3) == 0
assert Poly(e1,p).all_coeffs()[::-1] == [0,-2,-7,-5,5,7,2]
assert Poly(e2,p).all_coeffs()[::-1] == [0,0,0,0,-2,-3,3,2]

# Cancellation of the last node at its own primitive.
assert expand(w*H*n-a*(k+1)*(n-lmb*m)
              - (w*H*n-a*(k+1)*n+a*(k+1)*lmb*m)) == 0
assert expand(a*((k+1)-lmb)*n-a*(k+1)*m
              - (a*(k+1)*(n-m)-a*lmb*n)) == 0
# Exact successive mark differences before and after the last repeat.
next_before = w*(z*T-H*n)+b*(k+2)*n
prior_before = w*T+b*(k+1)*m
assert expand(next_before-z*prior_before
              - ((b*(k+2)-w*H)*n-b*z*(k+1)*m)) == 0
next_after = w*(z*T-H*mu/(k+2))+b*mu+delta*(k+2)
prior_after = w*T+b*mu+delta*(k+1)
assert cancel(next_after-z*prior_after
              - ((1-z)*b*mu+delta*((k+2)-z*(k+1))-w*H*mu/(k+2))) == 0
print("zero-fourth factors and actual fourth/fifth/sixth primitive recurrence PASS")
