#!/usr/bin/env python3
"""Exact nonidentity checks for the physical no-early-kernel complementary old pair."""
from math import isqrt
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
prior = run_path(str(base / "sdirk16-nonsparse-one-fresh.py"))
Ball, one, zero, M, hull, mul, add, scale, peval, RT, mu, sep, margin, cover = (
    prior[k] for k in (
        "Ball", "one", "zero", "M", "hull", "mul", "add", "scale",
        "peval", "RT", "mu", "sep", "margin", "cover"
    )
)
K = [-one, 2 * one, -one / 2]

def xp(x):
    return [-x, one]

def D(F, T):
    return M(mul(xp(T), mu(F)))

def C(x, s):
    return ((5 - x) * s - 2 * (x - 1)) / (3 * s)

def old_hull(r):
    return [-r, r + 4, -5 * one, one]

def project(Q, T):
    w = D([zero] + Q, T) / sep(D(Q, T))
    N = mul(Q, hull([T, w]))
    tau = M([zero] + N) / sep(M(N))
    return w, tau

def secondary_gates(old, T, w, tau):
    s = sep(peval(K, old[1]))
    R = RT(T)
    N = hull([T, tau])
    Dw = sep(M(mul(hull(old), N)))
    Cw = sep(C(w, s))
    sep(peval(mu(K), w))
    column = zero
    for i, x in enumerate(old):
        Qi = hull([u for j, u in enumerate(old) if j != i])
        gx = sep(peval(K, x))
        Ni = M(mul(Qi, N))
        ddK = 2 - (w + x) / 2
        term = Dw * peval(Qi, w) / gx - 3 * s * Cw * (Ni + Dw * ddK / gx)
        column += peval(R, x) * term / sep(peval(Qi, x))
    return [
        Dw * peval(R, z) / sep(peval(K, z))
        - (1 + (z - w - 2) * C(z, s)) * column
        for z in old
    ]

def verify_nonidentity():
    old, T = [one, zero, 4 * one], 2 * one
    Q = hull(old)
    w, tau = project(Q, T)
    for i, a in enumerate(old + [w, tau, T]):
        for b in (old + [w, tau, T])[:i]:
            sep(a - b)
    gates = secondary_gates(old, T, w, tau)
    assert min(map(margin, gates)) > Ball.unit
    Q0, Q1 = map(old_hull, [zero, one])
    a0, a1 = [D(Q0, t) for t in (zero, one)]
    b0, b1 = [D([zero] + Q0, t) for t in (zero, one)]
    assert margin(a0 * b1 - b0 * a1) > Ball.unit // 16
    c0, c1 = [D(Q1, t) for t in (zero, one)]
    assert margin(a0 * c1 - c0 * a1) > Ball.unit // 256
    print("Complementary old-pair projection: 3 nonzero second-row gates, 2 vertical pivot determinants.")

def quotient_at_one(F):
    out = [F[-1]]
    for u in F[-2:0:-1]:
        out.append(u + out[-1])
    assert (F[0] + out[-1]).contains0()
    return out[::-1]

def square_root(U):
    assert U.lo > 0
    return Ball(isqrt(U.lo * Ball.unit), isqrt(U.hi * Ball.unit) + 1)

def mask_fibers():
    R0, R1, R2 = (prior[k] for k in ("R0", "R1", "R2"))
    r0, r1, r2, r3, r4 = map(list, zip(R0, R1, R2))
    a0 = r0
    a1 = add(scale(r4, -16), scale(r3, -4), scale(r2, -1))
    a2 = r4
    b0 = add(scale(r4, 64), scale(r3, 16), scale(r2, 4), r1)
    b1 = add(scale(r4, -8), scale(r3, -1))
    P = add(mul(a0, mul(b1, b1)), scale(mul(a1, mul(b0, b1)), -1),
            mul(a2, mul(b0, b0)))
    assert len(P) == 7
    central = cover(P, 120)
    assert len(central) == 4
    ans = []
    for T in central:
        r = -peval(b0, T) / sep(peval(b1, T))
        d = square_root(4 - r)
        ans.extend(((2 - d, T, 0), (2 + d, T, 0)))
    side = cover([peval(U, one) for U in (R0, R1, R2)], 120)
    assert len(side) == 2
    for T in side:
        vv = cover(quotient_at_one(RT(T)), 120)
        assert len(vv) == 3
        for u in vv:
            ans.extend(((4 - u, T, 1), (u, T, 2)))
    return ans

def verify_single_mask():
    out = []
    for a, T, m in mask_fibers():
        old = [one, a, 4 - a]
        c = old[m]
        s = sep(peval(K, a))
        for x in old:
            sep(C(x, s))  # no old first live row
        w, tau = project(hull(old), T)
        sites = old + [T, w, tau]
        for i, x in enumerate(sites):
            for y in sites[:i]:
                sep(x - y)
        Dw = sep(M(hull(old + [T, tau])))
        Dc = sep(M(hull([u for j, u in enumerate(old) if j != m] + [T, tau, w])))
        out.append(Dw * peval(mu(K), w) + Dc * peval(K, c) * sep(C(w, s)))
    assert len(out) == 20 and min(map(margin, out)) > Ball.unit // 64
    print("Exactly one mask: 8 central and 12 side ordered fibers excluded; margin > 2^-6.")

if __name__ == "__main__":
    verify_nonidentity()
    verify_single_mask()
