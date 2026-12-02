"""Exact determinant units for all ordered distinct early clean pairs."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from sympy import Matrix, Poly, Rational, expand, gcd, groebner, symbols

signed = Path(__file__).resolve().parent.parent / (
    "erk12-nineteen-protected-two-three-fixed-active-signed-radau/replay.py"
)
spec = spec_from_file_location("signed_radau", signed)
radau = module_from_spec(spec)
spec.loader.exec_module(radau)
X, D5, integ = radau.X, radau.D5, radau.integ
a, b = symbols("a b")


def main():
    r = X
    sigma = r**2*(r-1)**2*(r-Rational(1, 2))
    assert Poly((r**3*(r-1)**3/6).diff(r)-sigma, r).is_zero
    for prime in (479, 1373):
        receipt = []
        for z, _, (c0, c1, c2), _, _ in radau.places(prime):
            fixed = Poly(X*D5, X, modulus=prime)
            G, rem = divmod(fixed, Poly(X-z, X, modulus=prime))
            assert rem.is_zero and G.degree() == 5
            W = (1-X)**3*(z-X)**3
            M = [integ(W*X**(j+1), prime) for j in range(5)]
            ra = G.as_expr().subs(X, a)
            rb = G.as_expr().subs(X, b)
            A = Matrix([
                [a**(k+2) * pow(k+2, -1, prime) for k in range(3)],
                [ra*(b**(k+3)*pow(k+3, -1, prime)
                     -a*b**(k+2)*pow(k+2, -1, prime))
                 - rb*a**(k+3)*pow(k+3, -1, prime) for k in range(3)],
                [M[k+2]-(a+b)*M[k+1]+a*b*M[k] for k in range(3)],
            ])
            h = a**3+c2*a**2+c1*a+c0
            qa = c1+c2*a+a**2
            algebra = groebner([h, b**2+(c2+a)*b+qa], b, a, modulus=prime)
            assert [str(p.LM(order=algebra.order)) for p in algebra.polys] == [
                "b**2*a**0", "b**0*a**3"
            ]
            reduced = Poly(algebra.reduce(expand(A.det()))[1], b)
            assert reduced.degree() <= 1
            U, V = reduced.nth(0), reduced.nth(1)
            h = Poly(h, a, modulus=prime)
            norm = Poly(U**2-(c2+a)*U*V+qa*V**2, a, modulus=prime).rem(h)
            assert gcd(norm, h).degree() == 0
            receipt.append((z, [int(g) % prime for g in norm.all_coeffs()]))
        print(prime, receipt)


if __name__ == "__main__":
    main()
