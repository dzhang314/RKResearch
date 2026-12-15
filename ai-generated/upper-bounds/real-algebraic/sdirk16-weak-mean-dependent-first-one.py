#!/usr/bin/env python3
"""Exclude first-live-1, both-missing-last in the dependent SDIRK10 chart."""
from math import isqrt
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
head = run_path(str(base / "sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball, dot, hull, integ, peval, prod, replay_root

_, v0, w0, z0, G, _, _ = replay_root(head["packet"] / "root.json")
P = hull([1 - G * x for x in (v0, w0, z0)])
moments = [integ(P, j) / G**j for j in range(7)]
zero, one = Ball.fromval(0), Ball.fromval(1)
det = head["det"]


def M(f):
    assert len(f) <= len(moments)
    return dot(moments, f)


def mul(p, q):
    out = [zero] * (len(p) + len(q) - 1)
    for j, a in enumerate(p):
        for k, b in enumerate(q):
            out[j + k] += a * b
    return out


def R(f):
    return [u - v for u, v in zip(
        [zero] + [a / (j + 1) for j, a in enumerate(f)],
        f + [zero],
    )]


def mark(y, f):
    return M([zero] + f) - y * M(f)


def separated(x):
    assert not x.contains0()
    return x


def divided(x, d):
    return x / separated(d)


r = isqrt(2 * Ball.unit**2)
assert r*r < 2 * Ball.unit**2 < (r + 1)**2
rt = Ball(r, r + 1)
checked = 0
for pair, (a, b) in enumerate((
    (2 - rt, 2 + rt), (2 - rt, 3 - 2*rt), (2 + rt, 3 + 2*rt),
)):
    for orientation, (tau, T) in enumerate(((a, b), (b, a))):
        Q = hull([tau, T])
        F = R(Q)
        Qm = mul(Q, [-one, one])
        f1, f3 = R(Qm), R(F)
        A = lambda f: M(mul(Q, f))
        B = lambda f: mark(T, R(f))
        D = lambda f: mark(T, f)
        N = lambda f: mark(tau, R(f))
        separated(A(f1)*B(f3) - A(f3)*B(f1))

        def test(c):
            return det([[A(f), B(f), D(f), N(f)] for f in
                        (f1, mul(F, [-c, one]), f3, mul(Qm, [-c, one]))])

        g0, gp, gm = [test(c) for c in (zero, one, -one)]
        g1, g2 = (gp - gm) / 2, separated((gp + gm) / 2 - g0)
        if pair == 0:
            # At c=1 the exact polynomial identity 3 f1=2(X-1)F+f3
            # annihilates the determinant. This root collides with x1.
            assert gp.contains0()
            candidates = [g0 / g2]
        else:
            d = g1*g1 - 4*g0*g2
            assert d.lo > 0
            e = Ball(isqrt(d.lo * Ball.unit), isqrt(d.hi * Ball.unit) + 1)
            candidates = [(-g1 - e) / (2*g2), (-g1 + e) / (2*g2)]
            separated(candidates[0] - candidates[1])

        for c in candidates:
            for other in (one, tau, T):
                separated(c - other)
            fs = [f1, mul(F, [-c, one]), f3]
            rows = [[A(f), B(f), D(f)] for f in fs]
            denominator = separated(det(rows))
            rhs = [N(f) for f in fs]
            lam, mu, kappa = [
                det([[rhs[i] if k == j else rows[i][k] for k in range(3)]
                     for i in range(3)]) / denominator for j in range(3)
            ]
            Psi = lambda f: N(f) - lam*A(f) - mu*B(f) - kappa*D(f)
            s = divided(Psi(F), Psi(Qm))
            xi = divided(B(f3) - s*B(f1), A(f3) - s*A(f1))
            phi = lambda f: B(f) - xi*A(f)
            u = divided(phi([zero] + F) - s*phi([zero] + Qm),
                        phi(F) - s*phi(Qm))
            hull5 = mul(Q, hull([one, c, u]))
            v = divided(M([zero] + hull5), M(hull5))
            x = [one, c, u, v]
            live = x + [tau, T]
            for i in range(len(live)):
                for j in range(i):
                    separated(live[i] - live[j])

            def omit(xs, i):
                return xs[:i] + xs[i+1:]

            weights = [
                separated(divided(M(mul(Q, hull(omit(x, i)))),
                                  prod(xi - y for y in omit(x, i))))
                for i, xi in enumerate(x)
            ]
            t = [separated(peval(Q, xi)) for xi in x]
            z2 = s * t[1] * (c - one)
            left0 = A(F) - weights[1]*z2
            left1 = A([zero] + F) - c*weights[1]*z2
            z3 = divided(v*left0 - left1, weights[2]*(v-u))
            adj = [
                divided(phi(mul(Q, hull(omit(x[:3], i)))),
                        t[i]*prod(x[i] - y for y in omit(x[:3], i)))
                for i in (1, 2)
            ]
            gate = separated(phi(F) - adj[0]*z2 - adj[1]*z3)
            assert 32 * min(abs(gate.lo), abs(gate.hi)) > Ball.unit
            print("Old pair, orientation:", pair, orientation,
                  "second live clock:", head["enclose"](c, 9),
                  "residual:", head["enclose"](gate, 9))
            checked += 1
assert checked == 10
print("Dependent chart, first live 1, both missing last: 10 exact exclusions.")
