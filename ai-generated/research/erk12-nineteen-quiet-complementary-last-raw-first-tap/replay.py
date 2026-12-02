"""Exact four-site adjacency gates without reduction of any rough clock."""
import importlib.util
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = importlib.util.spec_from_file_location("packed_donors", source)
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)


def gates(prime, expected):
    xs, _, f, u1 = R.fixed(prime)
    jq = {z: R.J(R.divlin(R.F, z)) for z in xs}
    leaders, resultants = [], []
    for p in xs:
        sites = tuple(z for z in xs if z != p)

        def fixed_contact(k, z):
            K = R.ev(jq[z], k)/f[k] - R.ev(jq[z], p)/f[p]
            return u1(p, z)*K/R.Q(R.unit(z*(z-p), prime))

        def polynomial(k):
            I = R.interp(sites, [fixed_contact(k, z) for z in sites], prime)
            return [f[k]*c/R.unit(u1(p, k), prime) for c in R.mul_lin(I, k)]

        Ds = {k: polynomial(k) for k in sites}
        a, b, c, d = sites

        def remainder(k):
            return [(b-a)*x-(k-a)*y+(k-b)*z
                    for x, y, z in zip(Ds[k], Ds[b], Ds[a])]

        pair = (remainder(c), remainder(d))
        leaders.extend(R.md(R.unit(e[4], prime), prime) for e in pair)
        resultants.append(R.det([[0]*j + e + [0]*(3-j)
                                 for e in pair for j in range(4)], prime))

    assert len(leaders) == 10 and len(resultants) == 5
    assert all(leaders) and all(resultants)
    assert (prod(leaders) % prime, prod(resultants) % prime) == expected
    print(f"10 quartic leaders / 5 Sylvester determinants {expected} mod {prime}")


if __name__ == "__main__":
    R.SPLITS[1021] = (334, 395, 511, 627, 688)
    gates(181, (150, 45))
    gates(479, (147, 22))
    gates(1021, (459, 141))
