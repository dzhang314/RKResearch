"""Exact resultant for the active-origin, five-live-pair chart."""
from sympy import Poly, div, expand, gcd, resultant, symbols

X, p, w, q = symbols("X p w q")

def L(x):
    return 42*x**4 - 84*x**3 + 56*x**2 - 14*x + 1

def H(x):
    return x*L(x)

def G(x):
    return 252*x**5 - 630*x**4 + 560*x**3 - 210*x**2 + 30*x - 1

assert gcd(Poly(H(X), X), Poly(G(X), X)).degree() == 0
A = Poly(16*(G(p)*H(p/2)-H(p)*G(p/2))/p, p)
assert A.all_coeffs() == [2646, -14112, 30282, -34020, 21721, -7980, 1624, -168, 8]
D = G(p)*H(X)-H(p)*G(X)
C, remainder = div(D, (X-p)*(2*X-p), X)
assert Poly(remainder, p, X).rem(Poly(A.as_expr(), p, X)).is_zero
C = Poly(C, p, X).clear_denoms()[1].primitive()[1].as_expr()

def primitive(polynomial):
    return sum(v*X**(j+1)/(j+1) for (j,), v in Poly(polynomial, X).terms())

U = X**2*(X-p)**2
V = (1-X)**2*(X-q)**2
M = expand(12600*primitive(((w-X)*U + primitive(U))*V).subs(X, 1))
E = Poly(resultant(C.subs(X, w), M, w), p, q).primitive()[1]
F = Poly(resultant(C.subs(X, q), E.as_expr(), q), p).primitive()[1]
assert F.degree() == 81
assert gcd(A, F).is_one
for prime in [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]:
    am = Poly(A.as_expr(), p, modulus=prime)
    fm = Poly(F.as_expr(), p, modulus=prime)
    if am.degree()==8 and fm.degree()==81 and gcd(am, fm).is_one:
        print("preserved degrees 8,81 and modular gcd 1 at prime", prime)
        print("A coefficient residues (ascending):", [int(am.nth(i))%prime for i in range(9)])
        print("F mod A (ascending):", [int(fm.rem(am).nth(i))%prime for i in range(8)])
        break
else:
    raise AssertionError("no small degree-preserving modular receipt")
print("exact resultant degrees 8 and 81; exact gcd 1")
