"""Whole-field F15 delayed-pair saturation, with certified degree-preserving reductions."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import prod
from os import environ
from pathlib import Path
import sys

from flint import nmod_poly
import sympy as S

here = Path(__file__).resolve().parent
dep = "erk12-f15-degree-eight-truthful-head"
home = here.parent / dep
if not home.is_dir():
    home = Path(environ["RK_RESEARCH_DIR"]) / dep
m = home / "MANIFEST.sha256"
assert sha256(m.read_bytes()).hexdigest() == (
    "b04eb994b7cca0cd44be203f19a183cef865aac008d38fe4c5ab419c04dfe99f"
)
for line in m.read_text().splitlines():
    digest, path = line.split()
    assert sha256((home / path).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(home))
from geometry import exact, F, x, z, t


def red(a, p):
    q = Fraction(str(a))
    return (q.numerator * pow(q.denominator, -1, p)) % p


def polynomial_mod(f, p):
    return nmod_poly([red(a, p) for a in reversed(f.all_coeffs())], p)


def main():
    _, P, Bz, Rz, W = exact()
    assert S.Poly(W, t).LC() == S.Rational(1, 9)
    N = S.Poly(S.resultant(F.as_expr(), W, z), t).clear_denoms()[1].primitive()[1]
    assert N.degree() == 12 and N.content() == 1
    n = polynomial_mod(N, 101)
    assert n.degree() == 12
    fs = n.factor()[1]
    assert len(fs) == 1 and fs[0][0].degree() == 12 and fs[0][1] == 1
    print("primitive degree-12 w norm", N.as_expr())
    print("degree-preserving irreducibility at 101: [12]")

    p, zz, ww = 103, 5, 94
    e = pow(2, -1, p)
    for p0 in [P, Bz, Rz, W]:
        # Check the rational coefficients before specialization.
        for c in S.Poly(p0, x, z, t).coeffs():
            red(c, p)
    ff = polynomial_mod(F, p)
    wwpoly = polynomial_mod(S.Poly(W.subs(z, zz), t), p)
    assert ff.degree() == 4 and wwpoly.degree() == 3
    assert ff(zz) == wwpoly(ww) == 0
    assert ff.derivative()(zz) != 0 and wwpoly.derivative()(ww) != 0
    assert polynomial_mod(S.Poly(P, z), p)(zz) != 0

    X = nmod_poly([0, 1], p)
    K5 = X * polynomial_mod(S.Poly(Rz.subs(z, zz), x), p)
    S0 = [e, zz, ww]
    assert len(set([0, 1] + S0)) == 5
    assert all(K5(s) != 0 for s in [1] + S0)
    assert K5.degree() == 5 and K5.gcd(K5.derivative()).degree() == 0

    def card(s):
        U = K5 * (X - 1) * prod((X - u for u in S0 if u != s), start=X**0)
        return U * pow(int(U(s)), -1, p)

    C = [card(s) for s in S0]
    M = []
    for i in (0, 1):
        U = X**i * K5
        Q = nmod_poly([0] + [int(v) * pow(j + 1, -1, p) for j, v in enumerate(U)], p)
        L = Q - sum((Q(s) * V for s, V in zip(S0, C, strict=True)), X*0)
        assert L[0] == 0 and L.degree() <= 8
        assert all(L(s) == 0 for s in S0)
        M.append([
            nmod_poly([
                int(L[8 - d]) * pow((j + 9 - d)*(j + 10 - d), -1, p)
                for d in range(8)
            ], p)
            for j in range(3)
        ])
    D = [M[0][i]*M[1][j] - M[0][j]*M[1][i] for i, j in combinations(range(3), 2)]
    assert all(d[0] == 0 and d.degree() <= 13 for d in D)
    H = [d // X for d in D]
    assert all(h.degree() == 12 for h in H)
    gg = H[0].gcd(H[1]).gcd(H[2])
    assert gg == X**0
    print("simple guard-safe place", p, zz, ww, "actual horizon cardinal denominators live")
    print("three saturated minors: degrees", [q.degree() for q in H],
          "leading coefficients", [int(q[12]) for q in H],
          "constant coefficients", [int(q[0]) for q in H], "gcd", gg)


if __name__ == "__main__":
    main()
