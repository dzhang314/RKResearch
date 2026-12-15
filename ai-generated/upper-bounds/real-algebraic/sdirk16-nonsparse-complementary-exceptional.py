#!/usr/bin/env python3
"""Exact first-old exceptional closure for the complementary old-clock pair."""
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
p = run_path(str(base / "sdirk16-nonsparse-complementary-old-pair.py"))
Ball, K, one, zero, M, hull, mul, add, scale, peval, RT, xp, C, mu, sep, margin, cover, project = (
    p[k] for k in ("Ball", "K", "one", "zero", "M", "hull", "mul", "add", "scale",
                   "peval", "RT", "xp", "C", "mu", "sep", "margin", "cover", "project")
)
JN, R0, R1, R2 = (p["prior"][k] for k in ("JN", "R0", "R1", "R2"))

def distinct(nodes):
    for i, x in enumerate(nodes):
        for y in nodes[:i]:
            sep(x - y)

def residual(old, T, w, tau, t, chi):
    a = old[1]
    W = hull([T, tau])
    R = RT(T)
    Dw = sep(M(mul(hull(old), W)))
    Ra = sep(peval(R, a))
    ans = Dw * chi * Ra
    for i, x in enumerate(old):
        Qx = hull([y for j, y in enumerate(old) if i != j])
        gx = sep(peval(K, x))
        Ni = M(mul(Qx, W))
        Kdd = 2 - (w + x) / 2
        ans -= peval(R, x) / sep(peval(Qx, x)) * (
            Dw * (Kdd - t * peval(Qx, w)) / gx + Ni
        )
    return ans

def third(old, j, T, w, t):
    a = old[1]
    f = add(mul(xp(a), K), scale(hull(old), (a-w)*t))
    Jf = JN(f)
    R = RT(T)
    return ((peval(Jf, j) - (j-a) * peval(K, j)) * peval(R, a)
            - peval(Jf, a) * peval(R, j))

def verify():
    aa = cover([Ball.fromval(c) for c in (-6, 18, -9, 1)], 120)
    assert len(aa) == 3
    regular, singular = [], []
    for a in aa:
        b = 4-a
        old = [one, a, b]
        distinct(old)
        s = sep(peval(K, a))
        Q = hull(old)
        wstar = (3*a-1) / 2

        t0 = (a-5) / 8
        chi0 = (-49+33*a-4*a*a) / 16
        Jf = JN(add(mul(xp(a), K), scale(Q, -t0)))
        for j in (one, b):
            vj = peval(Jf, j) - (j-a) * peval(K, j)
            va = peval(Jf, a)
            tt = cover([vj * peval(R, a) - va * peval(R, j)
                        for R in (R0, R1, R2)], 110)
            assert len(tt) == 2
            for T in tt:
                w, tau = project(Q, T)
                distinct(old + [w, T, tau])
                sep(w-wstar)
                g = sep(w-a)
                regular.append(residual(old, T, w, tau, t0/g, chi0/g))

        w = wstar
        D = mul(Q, xp(w))
        G = mu(D)
        T = M([zero] + G) / sep(M(G))
        N = mul(D, xp(T))
        tau = M([zero] + N) / sep(M(N))
        distinct(old + [w, T, tau])
        A, B = 1 + (w-a-2)*C(w, s), (w-a-2)/(3*s)
        g0 = residual(old, T, w, tau, zero, B/s)
        g1 = residual(old, T, w, tau, one, (B-A)/s) - g0
        for j in (one, b):
            h0 = third(old, j, T, w, zero)
            h1 = third(old, j, T, w, one) - h0
            singular.append(g0*h1-g1*h0)
    assert len(regular) == 12 and min(map(margin, regular)) > Ball.unit // 64
    assert len(singular) == 6 and min(map(margin, singular)) > Ball.unit
    print("Exceptional first old: all 12 regular and 6 singular cuts pass; margins > 2^-6 and > 1.")

if __name__ == "__main__":
    verify()
