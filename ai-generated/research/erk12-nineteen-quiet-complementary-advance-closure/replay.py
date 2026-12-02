"""Exact fixed-root tests of the paid gA contact at the last rough row."""
import importlib.util
from itertools import permutations
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = importlib.util.spec_from_file_location("packed_donors", source)
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)


def contacts(prime, expected):
    xs, card, f, u1 = R.fixed(prime)
    weight = {z: R.unit(R.ev(R.J(card[z]), 1), prime) for z in xs}
    jq = {z: R.J(R.divlin(R.F, z)) for z in xs}

    def contact(p, r, z):
        k = R.ev(jq[z], r)/f[r] - R.ev(jq[z], p)/f[p]
        return u1(p, z)*k/R.Q(R.unit(z*(z-p), prime))

    gates = []
    for p, a, b, c, d in permutations(xs):
        later = (a, b, c, d)
        y = {z: R.unit(1-z, prime) for z in later}
        assert 3 % prime
        gamma = R.Q(2*y[d], 3)
        r = {z: weight[z]*y[z] for z in later}
        t = {z: r[z]*(y[z]-gamma) for z in later}
        delta = R.unit(r[c]*t[d] - r[d]*t[c], prime)

        def solve(first, second):
            return ((first*t[d]-second*r[d])/delta,
                    (second*r[c]-first*t[c])/delta)

        dgp = R.derivative(R.divlin(R.D, p))
        sigma = {z: 1/R.unit(R.ev(dgp, z)*u1(p, z), prime) for z in later}
        G = {d: -weight[d]*y[d]**2/2,
             c: weight[c]*y[c]**2*(R.Q(y[c], y[d])-R.Q(3, 2))}
        ell = R.interp((c, d), [G[z]/sigma[z] for z in (c, d)], prime)
        G[b] = sigma[b]*R.ev(ell, b)
        W_cb, W_db = solve(weight[b]*y[b]**2/2+G[b],
                           weight[b]*y[b]**2*(y[b]-y[d])/3)
        W_dc = weight[c]*y[c]**2*(y[c]-y[d])/R.unit(weight[d]*y[d]**2, prime)
        V = R.interp((b, c, d),
                     [(G[c]*W_cb+G[d]*W_db)/sigma[b],
                      G[d]*W_dc/sigma[c], R.Q(0)], prime)

        ca = R.interp(later, [contact(p, a, z) for z in later], prime)
        leader = R.unit(R.Q(b-p, R.unit(a-p, prime))*ca[3], prime)
        cb = R.interp((b, c, d),
                      [contact(p, b, z)-leader*z**3 for z in (b, c, d)],
                      prime) + [leader]
        actual_gate = []
        for j in range(4):
            Jb = -f[b]*cb[j]
            Jc, Jd = solve((ell[j] if j < 2 else 0)-r[b]*Jb, -t[b]*Jb)
            actual_gate.append((V[j] if j < 3 else 0)-G[b]*Jb-G[c]*Jc-G[d]*Jd)
        gates.append(R.res_cubic(ca, actual_gate, prime))

    assert len(gates) == 120 and all(gates) and prod(gates) % prime == expected
    print(f"120 exact padded gA-contact determinants, product {expected} mod {prime}")


if __name__ == "__main__":
    contacts(181, 113)
    contacts(479, 108)
