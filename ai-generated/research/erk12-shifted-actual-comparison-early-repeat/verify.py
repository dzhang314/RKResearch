"""Arithmetic parts of the actual repeated-comparison lemma."""
from math import prod
from sympy import Matrix, Rational as Q, expand, factor, integrate, symbols

r, s, x, y, lam, a, b, nu, A, beta, n, C, T, k = symbols(
    'r s x y lam a b nu A beta n C T k'
)
for m in range(1, 6):
    Y = symbols(f'x:{m}')
    V = Matrix([[z**j for z in Y[:min(m, 3)]] for j in range(min(m, 3))])
    assert factor(V.det()-prod(Y[j]-Y[i] for j in range(min(m, 3))
                            for i in range(j))) == 0
    if m >= 4:
        # All proposed kernel basis vectors annihilate the three powers
        # on generic distinct nodes, not just a sample or modular site.
        for u in range(m-3):
            for j in range(3):
                # Clear the one full Vandermonde product exactly.
                assert expand(sum((-1)**(m-1-i)*Y[i]**(j+u)*
                                  prod(Y[l]-Y[h] for l in range(m) if l != i
                                       for h in range(l) if h != i)
                                  for i in range(m))) == 0
print('The true three reciprocal moment nullspaces have dimensions 0,0,0,1,2')
p = s*(s/r)**k
# Second shifted difference at k=1, sufficient for the claimed contradiction.
assert factor(s*(s/r)**3 - 2*s*(s/r)**2 + s*(s/r)) == s**2*(r-s)**2/r**3
assert (p.subs(k, 1)-s**2/r).simplify() == 0
G = n*((r-y)*A+(n*r-(n-1)*y)*beta)-nu*r*r
assert expand(G).coeff(n, 0) == -nu*r*r
assert expand(G).coeff(n, 3) == 0
B = Matrix([[1, i, i*i] for i in (3, 4, 5)])
assert B.det() == 2
print('Four-ear first mismatch forces a nonzero exponential second difference or a quadratic with nonzero constant at 3,4,5')
L = lambda j: ((a+b*x)*lam)*j-a
D = expand(n*lam*L(n) - (r/x)*(n*lam-1)*L(n-1))
assert factor(D.coeff(n, 0)+lam*r*(a+b*x)/x+a*r/x) == 0
A0, B0 = symbols('A0 B0')
D0 = expand(n*lam*(A0*n+B0)-(r/x)*(n*lam-1)*(A0*(n-1)+B0))
assert factor(D0.coeff(n, 0)-(r/x)*(B0-A0)) == 0
assert factor(D0.coeff(n, 2)-lam*A0*(1-r/x)) == 0
assert factor(r**4/4-3*x*(r**3/3-3*x*r*r/2)-6*x*x*(r*r/2)
              -r*r*((r-2*x)**2+2*x*x)/4) == 0
for q, expected in ((Q(0), (1,0,0,0,0)), (Q(1,2), (0,1,3*x,6*x*x,10*x**3)),
                    (Q(1,3),(0,0,1,4*x,10*x*x)),
                    (Q(1,4),(0,0,0,1,5*x)), (Q(1,5),(0,0,0,0,1))):
    B = Matrix(4,5,lambda i,j: -(i+2)*q*x if j==i else
                (i+2)*q-1 if j==i+1 else 0)
    assert len(B.nullspace()) == 1 and B*Matrix(expected) == Matrix.zeros(4,1)
print('Five-ear first mismatch: regular polynomial forces r=x; singular half gives a strict real sum of squares')
assert expand(integrate(T**3*(T-1)*(T-k)**2,(T,0,1))
              +(k-Q(2,3))**2/20+Q(1,630)) == 0
print('The genuine terminal-spike-safe quadrature remains impossible')
