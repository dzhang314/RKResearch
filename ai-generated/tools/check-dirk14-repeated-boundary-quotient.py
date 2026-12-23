#!/usr/bin/env python3
"""Exact scalar exclusion of the repeated-nonzero tenth-row one-gap chart.

Derivation: DIRK14-NINE-ABSCISSAE-CUBIC-SQUARE-POOL.md,
'The quotient/opposite pairing is supported at just one active clock'.
Uses only rational polynomial arithmetic in SymPy; python-flint is optional.
No floating-point decisions and no assumptions about lift of residue roots.
"""
from itertools import combinations

import sympy as sp
from sympy.polys.matrices import DomainMatrix


def main():
    x = sp.Symbol("X")
    u, v, w = sp.symbols("u v w")
    variables = (u, v, w)
    jacobi = sp.Poly(sp.diff(sp.legendre(7, 2*x - 1), x) / 56, x)
    assert jacobi.as_expr() == (
        1 - 27*x + 225*x**2 - 825*x**3
        + 1485*x**4 - 1287*x**5 + 429*x**6
    )

    # D(0)=1, J(XD)=kD-k(0)*P, with u=1/k(0), v=k1/k0, w=k2/k0.
    d = [sp.Integer(1)]
    for i in range(1, 7):
        coefficient = jacobi.nth(i) - v*d[i-1]
        if i >= 2:
            coefficient += (u/sp.Integer(i)-w)*d[i-2]
        d.append(sp.expand(coefficient))
    tails = [sp.Poly(d[i], variables).clear_denoms()[1].as_expr()
             for i in (5, 6)]

    # H=(1-X)*sum(h_t X^t,t=0..4).  F=J(XD), with coeff F_{l+2}=d_l/(l+2).
    words = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    rows = []
    for i, j in words:
        row = []
        for t in range(5):
            row.append(sp.expand(sum(
                d[l] / sp.Integer(l+2) / sp.prod(range(l+3, l+3+j))
                / ((l+2+i+j+t+1)*(l+2+i+j+t+2))
                for l in range(5)
            )))
        # Nonzero rational scaling of each row does not change its kernel.
        den = sp.ilcm(*[sp.Poly(f, variables).clear_denoms()[0] for f in row])
        rows.append([sp.expand(den*f) for f in row])
    ring = sp.QQ.poly_ring(*variables)
    matrix = DomainMatrix.from_Matrix(sp.Matrix(rows)).convert_to(ring)

    # The nonzero H forces rank at most four.
    minors = []
    for inds in combinations(range(6), 5):
        det = ring.to_sympy(matrix.extract(list(inds), list(range(5))).det())
        minors.append(sp.Poly(det, variables).primitive()[1].as_expr())
    basis = sp.groebner(tails + minors, *variables, order="grevlex", domain=sp.QQ)
    assert basis.is_zero_dimensional
    assert len(basis.polys) == 21
    print("Initial exact ideal: 21 basis polynomials; zero-dimensional.")

    def reduce(f):
        return basis.reduce(sp.expand(f))[1]

    # Four-row signed cofactor vector.  On rank-four candidates it is either
    # zero or a multiple of the true H; on rank <=3 candidates it is zero.
    inds = [0, 1, 2, 3]
    h = [reduce((-1)**j * ring.to_sympy(
        matrix.extract(inds, [c for c in range(5) if c != j]).det()
    )) for j in range(5)]

    # The actual quotient pairing is supported at the literal origin and
    # a single nonliteral clock.  Remove the literal b1*D(0)*H(0)=h0/56.
    m = []
    for t in range(5):
        row = [reduce(sum(d[l]/sp.Integer((l+t+j+1)*(l+t+j+2))
                          for l in range(5))
                      - (sp.Rational(1, 56) if t == j == 0 else 0))
               for j in range(5)]
        m.append(reduce(sum(f*c for f, c in zip(row, h))))

    # The six 2-by-2 minors of the shifted moment matrix must vanish
    # on every actual candidate, also when the cofactor vector is zero.
    extra = [reduce(m[i]*m[j+1]-m[i+1]*m[j])
             for i in range(4) for j in range(i+1, 4)]
    assert all(extra)
    extra = [sp.Poly(f, variables).primitive()[1].as_expr() for f in extra]
    full = sp.groebner([p.as_expr() for p in basis.polys] + extra,
                       *variables, order="grevlex", domain=sp.QQ)
    assert len(full.polys) == 1 and full.polys[0].as_expr() == 1
    print("With the six literal-corrected moment minors: exact QQ basis [1].")
    print("PASS: repeated-nonzero tenth-row one-gap scalar chart excluded.")


if __name__ == "__main__":
    main()
