"""Independent exact specialization check of the fixed Cauchy inverse."""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
R = module_from_spec(spec)
spec.loader.exec_module(R)


def check(prime, expected):
    xs, _, f, U = R.fixed(prime)
    jq = {z: R.J(R.divlin(R.F, z)) for z in xs}
    determinants = []
    for p in xs:
        sites = tuple(z for z in xs if z != p)
        hp = {z: R.unit(prod(z-y for y in sites if y != z), prime) for z in sites}
        uu = {z: R.unit(U(p, z), prime) for z in sites}
        S = {z: R.unit(z*z*(z-p)**2*hp[z]/uu[z], prime) for z in sites}

        def M(k, z):
            K = R.ev(jq[z], k)/f[k] - R.ev(jq[z], p)/f[p]
            return f[k]*uu[z]*K/(uu[k]*z*(z-p)*hp[z])

        def inverse(k, z):
            B = Q(1, k-z) if k != z else Q(1, k*(1-k)) + Q(1, k-p)
            return S[k]*B/(132*S[z])

        for k in sites:
            for z in sites:
                assert R.md(sum(M(k, y)*inverse(y, z) for y in sites), prime) == int(k == z)
        determinants.append(R.det([[M(k, z) for z in sites] for k in sites], prime))
    assert all(determinants) and prod(determinants) % prime == expected
    print(f"5 fixed 4-by-4 inverse checks, determinant product {expected} mod {prime}")


if __name__ == "__main__":
    check(181, 61)
    check(479, 326)
