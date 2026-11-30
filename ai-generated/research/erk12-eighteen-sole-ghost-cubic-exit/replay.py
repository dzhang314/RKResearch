"""Exact cubic-room elimination, using python-flint 0.9.0."""
from fractions import Fraction as F
from pathlib import Path
import re

from flint import fmpz_mpoly_ctx, fmpz_poly, nmod_poly


def check_linear_arithmetic():
    # The j-th row is the coefficient list in x of
    # 60*int_{-1}^x (t+1)t^j dt/(x+1)^2.
    forward = [[30], [-10, 20], [5, -10, 15], [-3, 6, -9, 12]]
    for j, row in enumerate(forward):
        actual = [F(0)] * (j + 3)
        for i, r in enumerate(row):
            for k, v in enumerate([1, 2, 1]):
                actual[i + k] += F(r * v, 60)
        expected = [F(0)] * (j + 3)
        expected[j + 1] = F(1, j + 1)
        expected[j + 2] = F(1, j + 2)
        expected[0] = -((-1) ** (j + 1) * expected[j + 1]
                        + (-1) ** (j + 2) * expected[j + 2])
        assert actual == expected
    reverse = [[(-1) ** (j + i) * c for i, c in enumerate(row)]
               for j, row in enumerate(forward)]
    assert reverse == [[30], [10, 20], [5, 10, 15], [3, 6, 9, 12]]

    def mu(j):
        return F(1, j + 1) if j % 2 == 0 else F(0)

    def dd(j):
        return sum(mu(i) * mu(j - i - 1) for i in range(j))

    ell = [F(v, 16) for v in [-5, 0, 105, 0, -315, 0, 231]]
    d = [F(v, 8) for v in [0, 5, 0, -30, 0, 33]]

    def gate(q):
        return [3150 * sum(v * (dd(i + j + 2) - dd(i + j))
                           for i, v in enumerate(q)) for j in range(4)]

    assert gate(ell) == [0, 21, 0, 49]
    assert gate([F(0)] + d) == [0, -19, 0, -31]
    assert gate(d) == [-15, 0, -19, 0]
    print("Exact primitive and symmetric coefficient rows verified.")


def projection_quotients():
    ctx = fmpz_mpoly_ctx.get(("m", "u", "z"), "lex")
    m, u, z = ctx.gens()

    def D(t):
        return 33*t**5 - 30*t**3 + 5*t

    def L(t):
        return 231*t**6 - 315*t**4 + 105*t**2 - 5

    H, remainder = divmod(L(z)*D(u) - L(u)*D(z), u-z)
    assert not remainder
    K, remainder = divmod(z*L(u)*D(z) - u*L(z)*D(u), u-z)
    assert not remainder
    S = 2*D(u)*D(z)
    quartic, remainder = divmod(S*L(m) + 2*(H*m+K)*D(m), (m-u)*(m-z))
    assert not remainder

    def coefficient(poly, i):
        return ctx.from_dict({(0, j, k): v for (h, j, k), v in poly.terms() if h == i})

    A0, A1, A2, A3, A4 = [coefficient(quartic, i) for i in range(5)]
    a = A3 + A4*m
    b = A2 + m*a
    c = A1 + m*b
    assert quartic == A0 + m*c
    f = (15*u*u-10*u+5)*a + (20*u-10)*b + 30*c + (12*u**3-9*u*u+6*u-3)*A4
    g = (15*z*z+10*z+5)*a + (20*z+10)*b + 30*c + (12*z**3+9*z*z+6*z+3)*A4
    s = (19*a+15*c)*K + (19*H-21*S)*b + (31*H-49*S)*A4

    first = []
    for p, expected in zip((f, g, s), ((0, 24, 12), (0, 12, 24), (0, 32, 32))):
        quotient, remainder = divmod(quartic.resultant(p, "m"), A4**4)
        assert not remainder and quotient.degrees() == expected
        first.append(quotient)
    print("All three exact A4^4 divisions and first-projection bidegrees verified.", flush=True)

    def dense(p):
        a, b, c = p.degrees()
        assert a == c == 0
        terms = p.to_dict()
        return fmpz_poly([terms.get((0, i, 0), 0) for i in range(b + 1)])

    forbidden = fmpz_poly([0, 5, 0, -30, 0, 33])**36
    out = []
    for i, degree in [(1, 720), (2, 1140)]:
        projection = dense(first[0].resultant(first[i], "z"))
        assert projection.degree() == degree
        quotient, remainder = divmod(projection, forbidden)
        assert not remainder and quotient.degree() == degree - 180
        out.append(quotient)
        print(f"Exact integer projection degree {degree}; exact D(u)^36 quotient.", flush=True)
    return out


def check_residues(quotients):
    prime = 17
    left, right = [nmod_poly([int(c) % prime for c in p], prime) for p in quotients]
    assert (left.degree(), right.degree()) == (540, 960)
    assert (int(left[540]), int(right[960])) == (9, 13)
    assert left.gcd(right).is_one()
    lean = Path(__file__).with_name("ScalarCertificate.lean").read_text()
    def read_lean(name):
        match = re.search(rf"private def {name} : List Nat := \[([^\]]+)\]", lean)
        assert match
        descending = [int(s) for s in match.group(1).split(",")]
        assert all(0 <= c < prime for c in descending)
        return descending[::-1]

    for name, poly in (("left", left), ("right", right)):
        assert read_lean(name) == list(map(int, poly))
    u, v = [nmod_poly(read_lean(name), prime)
            for name in ("leftMultiplier", "rightMultiplier")]
    assert u.degree() < right.degree() and v.degree() < left.degree()
    assert (left*u + right*v).is_one()
    print("Degree-preserving mod 17 residues 9,13; gcd 1; Lean data and Bezout match.")


if __name__ == "__main__":
    check_linear_arithmetic()
    check_residues(projection_quotients())
