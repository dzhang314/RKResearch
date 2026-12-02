"""Exact full-quartic zero-clock eigenpencil obstruction."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path
import sympy as sp
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
R = module_from_spec(spec)
spec.loader.exec_module(R)
L = sp.Symbol("l")


def run(prime, expected):
    xs = R.split(prime)
    results = []
    for p in xs:
        sites = tuple(k for k in xs if k != p)
        B = sp.Matrix([[Q(1, k-z) if k != z else Q(1, k*(1-k))+Q(1, k-p)
                        for z in sites] for k in sites])
        md = lambda x: R.md(x, prime)
        poly = lambda x: sp.Poly(x, L, modulus=prime)
        matrix = (sp.diag(*sites)*B.T).applyfunc(md)
        chi = poly(matrix.charpoly(L).as_expr())
        assert chi.is_monic and chi.degree() == 4
        r = [poly(x).rem(chi) for x in (L*sp.eye(4)-matrix).adjugate()[:, 0]]
        inverse = [sp.invert(x, chi) for x in r]
        assert all((a*b).rem(chi).is_one for a,b in zip(r, inverse))
        BI = B.inv().applyfunc(md)
        h = [R.unit(prod(k-z for z in sites if z != k), prime) for k in sites]
        cardinal = [R.interp(sites, [int(k == z) for z in sites], prime) for k in sites]

        def coeffs(j):
            out = [sum(r[i]*inverse[k]*md(Q(h[i], sites[i]*h[k]))*
                       int(BI[i,k])*sites[k]**j for k in range(4)).rem(chi)
                   for i in range(4)]
            cs = [sum(out[i]*md(cardinal[i][m]) for i in range(4)).rem(chi)
                  for m in range(4)]
            assert cs.pop().is_zero
            return cs

        def det(rows):
            if len(rows) == 1:
                return rows[0][0]
            return sum((-1)**i * rows[0][i] *
                       det([row[:i]+row[i+1:] for row in rows[1:]])
                       for i in range(len(rows))).rem(chi)

        a, b, zero = coeffs(1), coeffs(2), poly(0)
        gate = det([a+[zero], [zero]+a, b+[zero], [zero]+b])
        norm = int(gate.resultant(chi)) % prime
        assert norm
        results.append(norm)
    assert len(results) == 5 and prod(results) % prime == expected
    print(f"5 exact zero-clock quartic-algebra determinant norms {expected} mod {prime}")


if __name__ == "__main__":
    run(181, 47)
    run(479, 366)
