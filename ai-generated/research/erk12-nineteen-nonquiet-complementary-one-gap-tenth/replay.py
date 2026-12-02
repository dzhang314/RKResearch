"""Additional fixed four-by-four gates for first honest positions 10/12."""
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


def check(prime, expected):
    roots = A.split(prime)
    f = A.J(A.F)
    fval = {a: A.unit(A.ev(f, a), prime) for a in roots}
    determinants = []
    for z, y, a in permutations(roots, 3):
        models = [[0]*(i+1) + [-z, 1] for i in range(4)]
        first = [A.J(b) for b in models]
        second = [A.J(b) for b in first]
        rows = [[A.ev(b, r) for b in first] for r in (z, y, a)]
        rows.append([A.ev(b, y)/fval[y] - A.ev(b, z)/fval[z] for b in second])
        d = A.det(rows, prime)
        assert d
        determinants.append(d)
    assert len(determinants) == 60 and prod(determinants) % prime == expected
    print(f"60 third-honest contact matrices: {expected} mod {prime}")


if __name__ == "__main__":
    A.SPLITS[1013] = (347,468,507,546,667)
    for prime, expected in ((181,2), (479,311), (1013,84)):
        check(prime, expected)
