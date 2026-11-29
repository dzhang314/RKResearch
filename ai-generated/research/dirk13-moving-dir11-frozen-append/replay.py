"""Independent exact Jacobi calculation for the frozen-prefix filter."""
from fractions import Fraction as Q
from math import comb
from sympy import Poly, Symbol

x = Symbol("x")
def jacobi(n):
    # Shifted symmetric Jacobi P_n^(1,1)(2x-1) in Bernstein form.
    return Poly(sum(comb(n+1,k)*comb(n+1,n-k)*(x-1)**(n-k)*x**k
                    for k in range(n+1))/(n+1), x)

def integrate(poly):
    return sum((Q(int(c.p), int(c.q))/(j+1)
                for (j,), c in Poly(poly, x).terms()), Q(0))

j4, j5 = jacobi(4), jacobi(5)
assert (j4.LC(), j5.LC()) == (42,132)
assert j4.as_expr().subs(x,1-x).expand() == j4.as_expr()
assert j5.as_expr().subs(x,1-x).expand() == -j5.as_expr()
w = x*(1-x)
for j in range(4):
    assert all(integrate(w*x**j*p.as_expr()) == 0 for p in (j4,j5))
a,b,c,d = [integrate(w*x**k*p.monic().as_expr())
           for k in (4,5) for p in (j4,j5)]
assert (a,b,c,d) == (Q(1,582120), Q(0), Q(1,232848), Q(1,9513504))
assert 12*Q(7,22)*a == Q(1,152460)
assert c/a == Q(5,2) and d/a*Q(22,7) == Q(5,26)
print("Jacobi moments:",a,b,c,d)
print("clock sum: 5/2 + (5/26) J4(z)/J5(z)")
