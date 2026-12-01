"""Exact coefficient independence for the remaining 10/12/13 tuple."""
import importlib.util
from itertools import permutations
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
base = Path(__file__).resolve().parents[1] / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py"
spec = importlib.util.spec_from_file_location("packed_donors", base)
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)


def run(prime, expected):
    xs, _, f, u1 = R.fixed(prime)
    jq = {z: R.J(R.divlin(R.F, z)) for z in xs}
    def contact(p, r, z):
        k = R.ev(jq[z], r)/f[r]-R.ev(jq[z], p)/f[p]
        return u1(p, z)*k/R.Q(R.unit(z*(z-p), prime))
    gates = []
    for p, a, b in permutations(xs, 3):
        zs = [z for z in xs if z != p]
        ca = R.interp(zs, [contact(p, a, z) for z in zs], prime)
        R.unit(ca[3], prime)
        mu = R.Q(b-p, R.unit(a-p, prime))
        lead = R.unit(mu*ca[3], prime)
        zs = [z for z in zs if z != a]
        cb = R.interp(zs, [contact(p, b, z)-lead*z**3 for z in zs], prime) + [lead]
        h = [R.Q(1)]
        for z in zs:
            h = R.mul_lin(h, z)
        d2 = [b-mu*a for a, b in zip(ca, cb)]
        assert d2.pop() == 0 and len(d2) == 3
        cols = [ca, [R.Q(0)]+d2, d2+[R.Q(0)], h]
        gates.append(R.det(list(zip(*cols)), prime))
    assert len(gates) == 60 and all(gates) and prod(gates) % prime == expected
    print(f"60 exact fixed degree-three independence gates, product {expected} mod {prime}")


if __name__ == "__main__":
    run(181, 87)
    run(479, 61)
