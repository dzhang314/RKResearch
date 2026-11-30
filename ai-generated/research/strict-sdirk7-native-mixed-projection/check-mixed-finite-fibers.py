#!/usr/bin/env python3
"""Exact independent mixed degree-30 projection, guards and joint finite roots."""

import ast
from math import factorial
from pathlib import Path
import re
import sys

import sympy as s

z, v = s.symbols("z v")


def beta(a, b, k=0):
    return s.expand(sum(
        ai * bj * z**(i+j)
        * s.Rational(factorial(i+k)*factorial(j), factorial(i+j+k+1))
        for i, ai in enumerate(a) for j, bj in enumerate(b)
    ))


def advance(a):
    return tuple(
        (a[i-1]/s.Integer(i) if i else 0) - (a[i] if i < len(a) else 0)
        for i in range(len(a)+1)
    )


def qpoly(x):
    return s.Poly(x, z, domain=s.QQ)


def coeffs(x):
    p = s.Poly(x, v)
    assert p.degree() == 3
    return [p.coeff_monomial(v**i) for i in range(4)]


def main(show_intervals=False):
    H = (1,-2,s.Rational(1,2))
    K = (v*v*(v-1),-v*(v-2)*(2*v-1),(v-2)*(v-1)**2/2)
    q = 5040*beta(advance(H), advance(K))
    G = s.Matrix([
        [6300,12600,1260,105], [12600,24480,2340,180],
        [1260,2340,210,15], [105,180,15,1],
    ])
    A = s.Matrix([-v*v*(2*v-1), z*v*(v-1)**2/2,
                  -z*z*(v-2)*(v-1)*(2*v-1)/2, z**3*(v-2)*(2*v*v-6*v+3)/2])
    Z = s.Matrix([-2,z/2,-z*z,z**3])
    g = s.expand(2*(Z.T*G*A)[0])

    data = Path(__file__).with_name("SDIRKSevenMixedProjection.lean").read_text()
    raw = re.search(r"def mixedFactor30Coeffs : List ℤ :=\s*(\[[^\]]*\])", data, re.S)
    assert raw is not None
    ast_coeffs = ast.literal_eval(raw.group(1))
    assert len(ast_coeffs) == 31 and ast_coeffs[30] == 11 and ast_coeffs[0] != 0
    f = sum(a*z**i for i,a in enumerate(ast_coeffs))
    F = qpoly(f)
    assert F.degree() == 30 and F.is_irreducible

    # Compare the ordinary fixed cubic Sylvester projection and the small
    # signed Bézout determinant on this exact pair, not merely root sets.
    a,b = coeffs(q),coeffs(g)
    assert all(qpoly(p).degree() == 6 for p in (a[3],b[3]))
    resultant = s.resultant(q,g,v)
    assert s.expand(resultant-48*z**4*f) == 0
    C = lambda i,j: a[i]*b[j]-a[j]*b[i]
    M = s.Matrix([[C(1,0), C(2,0), C(3,0)],
                  [C(2,0), C(3,0)+C(2,1), C(3,1)],
                  [C(3,0), C(3,1), C(3,2)]])
    assert s.expand(M.det()+resultant) == 0

    # These guards are independent of the determinant identity. In
    # particular we do not infer a finite joint shadow from projection
    # overlap or assume the evaluated cubic leading coefficients survive.
    D = qpoly(M[1,1]*M[2,2]-M[1,2]*M[2,1])
    N = qpoly(M[1,2]*M[2,0]-M[2,2]*M[1,0])
    assert D.degree() == 24
    bD,bF,c = D.gcdex(F)
    assert c == 1 and bD*D+bF*F == 1
    assert all(s.gcd(qpoly(c),F) == 1 for c in (z,a[3],b[3]))
    F13 = s.Poly(f,z,modulus=13)
    D13 = s.Poly(D.as_expr(),z,modulus=13)
    assert (F13.degree(),D13.degree()) == (30,24)
    assert [(p.degree(),e) for p,e in F13.factor_list()[1]] == [(6,1),(12,1),(12,1)]
    assert s.gcd(F13,D13).degree() == 0

    # Decode a single joint s in the exact rational coefficient algebra
    # and substitute into both genuine cubics before drawing real claims.
    V0 = (bD*N).rem(F)
    assert V0.degree() == 29 and (D*V0-N).rem(F).is_zero

    def read(cs):
        out = qpoly(0)
        for c in reversed(cs):
            out = (out*V0+qpoly(c)).rem(F)
        return out

    assert read(a).is_zero and read(b).is_zero
    for guard in ([0,1], [-1,1], [-2,1], [-2,3], [1,2,-1], [-2,1,4,-1]):
        assert s.gcd(F,read(guard)) == 1

    intervals = F.intervals(eps=s.Rational(1,1000))
    assert len(intervals) == 14 and F.count_roots(-s.oo,s.oo) == 14
    assert all(lo > 0 and lo < hi and multiplicity == 1
               for (lo,hi),multiplicity in intervals)
    assert all(a[0][1] < b[0][0] for a,b in zip(intervals,intervals[1:]))
    print("fixed cubic resultant = 48*z^4*F30; both leading degrees and the fiber minor checked")
    print("14 positive simple real scalar pairs; unique exact joint spacing on every F30 root")
    if show_intervals:
        for (lo,hi),_ in intervals:
            print(f"({lo}, {hi})")


if __name__ == "__main__":
    main("--intervals" in sys.argv)
