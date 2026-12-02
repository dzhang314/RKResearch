"""Fixed degree-three pencil and independent cofactor determinant gates."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
from flint import nmod_poly
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
A = module_from_spec(spec)
spec.loader.exec_module(A)


def det(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**i * x * det([r[:i] + r[i+1:] for r in matrix[1:]])
               for i, x in enumerate(matrix[0]))


def pencil(z, y, roots, prime):
    def poly(values):
        return nmod_poly([A.md(x, prime) for x in values], prime)
    f = A.J(A.F)
    fval = {a: A.unit(A.ev(f, a), prime) for a in roots}
    sites = [a for a in roots if a != z]
    models = [[0]*(i+2) + [-z, 1] for i in range(4)]
    adv = [A.J(b) for b in models]
    deriv = [A.derivative(b) for b in models]
    values = {a: [A.ev(b, a) for b in models] for a in sites}
    derivatives = {a: [A.ev(b, a) for b in deriv] for a in sites}
    matrix = [[poly([A.ev(b, a)-fval[a]*A.ev(b, z)/fval[z],
                     -(a-y)*values[a][i]]) for i, b in enumerate(adv)]
              for a in sites]
    tests = []
    for row in range(4):
        # Column row of adj(M) consists of the signed cofactors of row row.
        q = [(-1)**(row+j) * det([r[:j] + r[j+1:] for i, r in enumerate(matrix)
                                  if i != row]) for j in range(4)]
        v = [sum(c*x for c, x in zip(q, values[a])) for a in sites]
        u = [sum(c*x*(a-z) for c, x in zip(q, derivatives[a])) for a in sites]
        tests.append(det([[w, a*w, t, a*t] for a, w, t in zip(sites, v, u)]))
    return det(matrix), tests


def check(prime, expected):
    roots = A.split(prime)
    leaders, endpoints, witnesses = [], [], []
    for z, y in permutations(roots, 2):
        d, tests = pencil(z, y, roots, prime)
        assert d.degree() == 3 and d.gcd(d.derivative()).degree() == 0
        leaders.append(int(d.leading_coefficient()))
        endpoints.append(int(d(0))*int(d(1)) % prime)
        witnesses.append(next(i+1 for i, test in enumerate(tests)
                              if d.gcd(test).degree() == 0))
    values = tuple(prod(x) % prime for x in (leaders, endpoints, witnesses))
    assert len(leaders) == 20 and values == expected
    print(f"20 cubic pencils, endpoints and cofactor witnesses: {values} mod {prime}")


if __name__ == "__main__":
    A.SPLITS[1013] = (347,468,507,546,667)
    A.SPLITS[1549] = (238,392,775,1158,1312)
    for prime, expected in ((181,(12,54,4)), (479,(330,187,1)),
                            (1013,(125,818,1)), (1549,(925,703,1))):
        check(prime, expected)
