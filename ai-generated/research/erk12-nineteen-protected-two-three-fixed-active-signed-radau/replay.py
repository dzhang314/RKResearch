"""Exact arithmetic for the signed Radau triple (no tableau solver)."""
from sympy import Matrix, Poly, Rational, gcd, symbols

X = symbols("X")
D5 = 132*X**5 - 330*X**4 + 300*X**3 - 120*X**2 + 20*X - 1


def red(value, prime):
    value = Rational(value)
    return int(value.p) * pow(int(value.q), -1, prime) % prime


def integ(poly, prime):
    return sum(red(a, prime) * pow(j[0]+1, -1, prime)
               for j, a in Poly(poly, X).terms()) % prime


def places(prime):
    fixed = Poly(D5, X, modulus=prime)
    roots = [z for z in range(prime) if not fixed.eval(z)]
    assert fixed.degree() == 5 and len(roots) == 5
    assert 0 not in roots and 1 not in roots
    for z in roots:
        S = (1-X)**2 * (X-z)**2 * (Rational(z+1, 2)-X)
        m = [integ(S*X**j, prime) for j in range(7)]
        H = Matrix(3, 3, lambda i, j: m[1+i+j])
        det = int(H.det()) % prime
        assert det
        c0, c1, c2 = [int(r) % prime for r in
                      -pow(det, -1, prime)*H.adjugate()*Matrix(m[4:7])]
        h = Poly(X**3 + c2*X**2 + c1*X + c0, X, modulus=prime)
        B = Poly(m[3]+(c2+X)*m[2]+(c1+c2*X+X**2)*m[1], X, modulus=prime)
        signed_origin = (m[3]+c2*m[2]+c1*m[1]+c0*m[0]) % prime
        assert h.eval(0) and h.eval(1) and signed_origin
        assert all(gcd(h, f).degree() == 0 for f in (h.diff(), fixed, B))
        yield z, det, (c0, c1, c2), signed_origin, int(h.eval(1)) % prime


def main():
    rho = X*(1-5*X+5*X**2)
    chi = (X-1)*rho
    jacobi_primitive = X**2*(X-1)**2*(X-Rational(1, 2))
    derivative = (X*chi).diff(X)
    assert Poly(jacobi_primitive.diff(X)-chi, X).is_zero
    assert derivative.subs(X, 1) == 1
    for test in ((1-X)*chi, X*chi, X*derivative):
        m = sum(a/Rational(j[0]+1) for j, a in Poly(test, X).terms())
        assert m == 0
    for p in (479, 1373):
        print(p, list(places(p)))


if __name__ == "__main__":
    main()
