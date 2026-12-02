"""Exact fixed grade-seven contact gates for first honest positions 10/11."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
A = module_from_spec(spec)
spec.loader.exec_module(A)


def det3(m):
    return sum(m[0][i] * (m[1][(i+1) % 3] * m[2][(i+2) % 3]
                          - m[1][(i+2) % 3] * m[2][(i+1) % 3])
               for i in range(3))


def kernel_line(m, prime):
    cofactors = [(-1)**j * det3([r[:j] + r[j+1:] for r in m])
                 for j in range(4)]
    unit = next((x for x in reversed(cofactors) if A.md(x, prime)), None)
    assert unit is not None
    return [c / unit for c in cofactors]


def check(prime, expected):
    roots = A.split(prime)
    f = A.J(A.F)
    fval = {a: A.unit(A.ev(f, a), prime) for a in roots}
    assert all(A.md(A.ev(A.derivative(A.F), a), prime) for a in roots)
    quotient_primitives = {a: A.J(A.divlin(A.F, a)) for a in roots}
    determinants = []
    for z, y in permutations(roots, 2):
        sites = [a for a in roots if a != z]
        models = [[0]*(i+1) + [-z, 1] for i in range(4)]
        first = [A.J(b) for b in models]
        second = [A.J(b) for b in first]
        rows = [[A.ev(b, r) for b in first] for r in (z, y)]
        rows.append([A.ev(b, y)/fval[y] - A.ev(b, z)/fval[z] for b in second])
        q = kernel_line(rows, prime)
        for row in rows:
            assert sum(a*b for a, b in zip(row, q)) == 0
        jb = A.J(A.mul_lin([0, *q], z))
        jjb = A.J(jb)
        first_normalization = A.ev(jjb, z)/fval[z]
        vals = [[], []]
        for a in sites:
            pa = quotient_primitives[a]
            contact = A.ev(pa, y)/fval[y] - A.ev(pa, z)/fval[z]
            A.unit(contact, prime)
            mult = contact / A.unit(a*(a-z), prime)
            vals[0].append(mult * (A.ev(jjb, a) - first_normalization*fval[a]))
            vals[1].append(mult * (a-y) * A.ev(jb, a))
        cubics = [A.interp(sites, v, prime) for v in vals]
        # The characteristic-zero divisibility is paid by the three
        # genuine moments. Surrogates use residues for the fixed roots.
        assert all(A.md(A.ev(p, y), prime) == 0 for p in cubics)
        a, b = [A.divlin(p, y) for p in cubics]
        determinant = A.det([a+[0], [0]+a, b+[0], [0]+b], prime)
        assert determinant
        determinants.append(determinant)
    assert len(determinants) == 20 and prod(determinants) % prime == expected
    print(f"20 original adjacent-honest quadratic gates: {expected} mod {prime}")


if __name__ == "__main__":
    A.SPLITS[1013] = (347,468,507,546,667)
    A.SPLITS[1549] = (238,392,775,1158,1312)
    for prime, expected in ((181,129), (479,30), (1013,1004), (1549,524)):
        check(prime, expected)
