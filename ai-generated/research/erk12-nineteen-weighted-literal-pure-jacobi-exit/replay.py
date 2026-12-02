"""Characteristic-zero scalar exit for a paid pure quiet Jacobi repeat."""
from sympy import Matrix, Poly, QQ, factor, gcd, symbols

X, e = symbols("X e")
D5 = 132*e**5-330*e**4+300*e**3-120*e**2+20*e-1


def I(f):
    return sum(c/(j[0]+1) for j, c in Poly(f, X).terms())


S = (1-X)**2*(X-e)**2*((1+e)/2-X)
m = [I(S*X**j) for j in range(7)]
rows = [[e**(k+1)/(k+1) for k in range(1, 6)],
        [m[k+1] for k in range(1, 6)]]
rows += [[k*m[k-1+j] for k in range(1, 6)] for j in range(3)]
det = Poly(Matrix(rows).det(method="domain-ge"), e, domain=QQ)
assert det.degree() == 17
assert gcd(det, Poly(D5, e, domain=QQ)).degree() == 0
print("determinant:", factor(det.as_expr()))
print("fixed quintic gcd: 1")
