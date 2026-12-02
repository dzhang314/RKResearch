"""Exact units for the two-layer paired-clock and primitive tests."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from sympy import Matrix, Poly, expand, gcd, groebner, symbols

signed = Path(__file__).resolve().parent.parent / (
    "erk12-nineteen-protected-two-three-fixed-active-signed-radau/replay.py"
)
spec = spec_from_file_location("signed_radau", signed)
radau = module_from_spec(spec)
spec.loader.exec_module(radau)
X, D5 = radau.X, radau.D5
p, b = symbols("p b")


def main():
    for prime in (479, 1373):
        receipt = []
        for z, _, (c0, c1, c2), _, _ in radau.places(prime):
            fixed = Poly(X*D5, X, modulus=prime)
            g = fixed.exquo(Poly(X-z, X, modulus=prime)).as_expr()
            H = p**3+c2*p**2+c1*p+c0
            qa = c1+c2*p+p**2
            algebra = groebner([H, b**2+(c2+p)*b+qa], b, p, modulus=prime)
            assert [str(f.LM(order=algebra.order)) for f in algebra.polys] == [
                "b**2*p**0", "b**0*p**3"
            ]
            h = -c2-p-b

            def reduced(expr):
                return algebra.reduce(expand(expr))[1]

            def primitive(k, t):
                return (t**(k+4)*pow(k+4, -1, prime)
                        -(p+b)*t**(k+3)*pow(k+3, -1, prime)
                        +p*b*t**(k+2)*pow(k+2, -1, prime))

            def norm(expr):
                form = Poly(reduced(expr), b)
                assert form.degree() <= 1
                U, V = form.nth(0), form.nth(1)
                hull = Poly(H, p, modulus=prime)
                N = Poly(U**2-(c2+p)*U*V+qa*V**2, p, modulus=prime).rem(hull)
                assert gcd(N, hull).degree() == 0
                return [int(a) % prime for a in N.all_coeffs()]

            a = g.subs(X, p)
            pair = p**5*g.subs(X, b)-b**3*(6*b*b-15*p*b+10*p*p)*a
            cut = Matrix([[reduced(a*primitive(k, t)-g.subs(X, t)*primitive(k, p))
                           for k in range(2)] for t in (b, h)]).det()
            receipt.append((z, norm(pair), norm(cut)))
        print(prime, receipt)


if __name__ == "__main__":
    main()
