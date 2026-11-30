"""Exact old-dictionary check for the exceptional-ratio reduction."""
import json
import sys
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
rho, X = sp.symbols("rho X")
doc = json.loads(
    (HERE.parent / "dirk13-two-free-copy-eight-bank/generic-eight.json").read_text()
)


def rat(data, variable):
    p, q = data
    def ev(coeff):
        return sum(sp.Rational(v) * variable**i for i, v in enumerate(coeff))
    return sp.cancel(ev(p) / ev(q))


def load(variable):
    c = sp.Matrix([rat(v, variable) for v in doc["c"]])
    A = sp.Matrix([[rat(v, variable) for v in row] for row in doc["A"]])
    D = sp.Matrix([[rat(v, variable) for v in row] for row in doc["D"]])
    return c, A, D


def power(c, n):
    return c.applyfunc(lambda u: u**n)


def run():
    c, A, D = load(rho)
    assert c == sp.Matrix([0, sp.Rational(1, 4), sp.Rational(1, 2),
                           sp.Rational(3, 4), 1, 1, -1, rho])
    assert (A * c - power(c, 2)/2).applyfunc(sp.cancel) == sp.zeros(8, 1)
    h = (A * power(c, 2) - power(c, 3)/3).applyfunc(sp.cancel)
    assert all(h[i] == 0 for i in (0, 5, 7))
    assert all(h[i].is_zero is False for i in (1, 2, 3, 4))
    H = sp.interpolate([(c[i], h[i]) for i in (1, 2, 3, 4)], X)
    assert H.subs(X, -1) == sp.Rational(53, 12)
    g = -(3*rho**2+8*rho+5)/(288*rho**2-282*rho+60)
    assert sp.cancel(h[6] - g) == 0
    defect = g - sp.Rational(53, 12)
    expected = -sp.Rational(5, 4) * (170*rho**2-165*rho+36) / (
        (3*rho-2)*(16*rho-5)
    )
    assert sp.cancel(defect - expected) == 0
    print("Literal old cubic height at -1:", sp.factor(g))
    print("Difference from its four-point dirty cubic:", sp.factor(defect))
    print("Exactly three nonpolar old exception ratios from the shallow rank.")

    c, A, D = load(-sp.Rational(5, 3))
    h = A * power(c, 2) - power(c, 3)/3
    assert h[6] == 0
    a = sp.Matrix([[c[6]**j for j in range(6)]])
    assert a * D == sp.eye(8)[6, :]
    integrals = sp.Matrix([[c[6]**(j+1)/(j+1) for j in range(6)]]) * D
    delta = sp.cancel((A[6, :] - integrals).dot(power(c, 5)))
    assert delta != 0
    assert A[6, :] - integrals == delta * D[5, :]
    pair = sp.Matrix.hstack(D*(power(c, 2).multiply_elementwise(h)),
                           D*(power(c, 3).multiply_elementwise(h)))
    assert pair.rank() == 2
    print("At -5/3 the fourth old evaluation is literal, but its primitive has leading correction:", delta)
    print("At -5/3 the two shallow dirty decoder residues really span B4 P1.")

    if "--original" in sys.argv:
        sys.path.insert(0, str(HERE.parent / "dirk14-twenty-one-restored"))
        import real21
        from flint import arb_mat as Mat, arb_poly as Poly
        A0, _ = real21.build()
        c = [real21.esum(A0[i]) for i in (0, 5, 7)]
        r = c[2] / real21.nz(c[1])
        assert real21.b("0.313") < r < real21.b("0.314")
        assert 0 not in 170*r**2-165*r+36
        B = Poly.from_roots([1-u for u in c])
        def m(k):
            return sum(B[j] / (j+k+1) for j in range(4))
        det = real21.nz(Mat([[m(i+j) for i in range(6)] for j in range(6)]).det())
        print("Original width-21 copy ratio:", r.str(20))
        print("Original signed B P5 Gram determinant:", det.str(25))


if __name__ == "__main__":
    run()
