"""Exact fixed remainder independence for the literal 10/11/13 obstruction."""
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

PRIME = 181


def rem(a, b):
    a = a.copy()
    for j in range(len(a)-1, len(b)-2, -1):
        v = a[j]/b[-1]
        for i, w in enumerate(b):
            a[j+1-len(b)+i] -= v*w
    return a[:len(b)-1]


def main():
    xs, _, f, u1 = R.fixed(PRIME)
    jq = {z: R.J(R.divlin(R.F, z)) for z in xs}
    def contact(p, r, z):
        k = R.ev(jq[z], r)/f[r]-R.ev(jq[z], p)/f[p]
        return u1(p, z)*k/R.Q(R.unit(z*(z-p), PRIME))
    gates = []
    for p, a, b in permutations(xs, 3):
        zs = [z for z in xs if z != p]
        ca = R.interp(zs, [contact(p, a, z) for z in zs], PRIME)
        R.unit(ca[3], PRIME)
        lead = R.unit(ca[3]*R.Q(b-p, a-p), PRIME)
        zs = [z for z in zs if z != a]
        cb = R.interp(zs, [contact(p, b, z)-lead*z**3 for z in zs], PRIME) + [lead]
        h = [R.Q(1)]
        for z in zs:
            h = R.mul_lin(h, z)
        cols = [rem([R.Q(0)]+cb, ca), rem(cb, ca), rem(h, ca)]
        gates.append(R.det(list(zip(*cols)), PRIME))
    assert len(gates) == 60 and all(gates) and prod(gates) % PRIME == 15
    print("60 exact fixed remainder determinants, nonzero product 15 mod 181")


if __name__ == "__main__":
    main()
