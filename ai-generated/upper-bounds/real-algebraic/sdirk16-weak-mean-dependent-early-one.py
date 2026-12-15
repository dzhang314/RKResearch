#!/usr/bin/env python3
"""Dependent SDIRK10: arbitrary-first rank guard and second-live-1 exclusion."""
from math import isqrt
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
head = run_path(str(base / "sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball, dot, hull, integ, peval, prod, replay_root

_, vp, wp, zp, G, _, _ = replay_root(head["packet"] / "root.json")
P = hull([1 - G*x for x in (vp, wp, zp)])
moments = [integ(P, j)/G**j for j in range(7)]
zero, one = Ball.fromval(0), Ball.fromval(1)
det = head["det"]


def M(f):
    assert len(f) <= 7
    return dot(moments, f)


def mul(p, q):
    out = [zero] * (len(p) + len(q) - 1)
    for j, a in enumerate(p):
        for k, b in enumerate(q):
            out[j+k] += a*b
    return out


def R(f):
    return [u-v for u, v in zip(
        [zero] + [a/(j+1) for j, a in enumerate(f)], f + [zero])]


def mark(y, f):
    return M([zero] + f) - y*M(f)


def separated(x):
    assert not x.contains0()
    return x


def divide(x, d):
    return x / separated(d)


def square_root(d):
    assert d.lo > 0
    return Ball(isqrt(d.lo*Ball.unit), isqrt(d.hi*Ball.unit)+1)


def omitted(xs, i):
    return xs[:i] + xs[i+1:]


def solve3(rows, rhs):
    d = separated(det(rows))
    return [det([[rhs[i] if k == j else rows[i][k] for k in range(3)]
                 for i in range(3)])/d for j in range(3)]


def check_frame(y, c, u, v, tau, T, Q, F, A, s, phi, margin):
    x = [y, c, u, v]
    live = x + [tau, T]
    for i, xi in enumerate(live):
        for xj in live[:i]:
            separated(xi-xj)
    weights = [separated(divide(M(mul(Q, hull(omitted(x, i)))),
                                prod(xi-xj for xj in omitted(x, i))))
               for i, xi in enumerate(x)]
    t = [separated(peval(Q, xi)) for xi in x]
    z2 = s*t[1]*(c-y)
    left0 = A(F)-weights[1]*z2
    left1 = A([zero]+F)-c*weights[1]*z2
    z3 = divide(v*left0-left1, weights[2]*(v-u))
    adj = [divide(phi(mul(Q, hull(omitted(x[:3], i)))),
                  t[i]*prod(x[i]-xj for xj in omitted(x[:3], i)))
           for i in (1, 2)]
    gate = separated(phi(F)-adj[0]*z2-adj[1]*z3)
    assert margin*min(abs(gate.lo), abs(gate.hi)) > Ball.unit
    return head["enclose"](gate, 9)


r2 = square_root(2*one)
checked = negatives = balanced_last = 0
for pair, (a, b) in enumerate((
    (2-r2, 2+r2), (2-r2, 3-2*r2), (2+r2, 3+2*r2),
)):
    for orientation, (tau, T) in enumerate(((a, b), (b, a))):
        Q = hull([tau, T])
        F = R(Q)
        JX = R([zero] + Q)
        XF = [zero] + F
        H = R(F)
        A = lambda f: M(mul(Q, f))
        B = lambda f: mark(T, R(f))
        D = lambda f: mark(T, f)
        N = lambda f: mark(tau, R(f))
        row = lambda f: [A(f), B(f), D(f)]
        def minor(f, g):
            return A(f)*B(g)-A(g)*B(f)

        # The first/third and second/third minors can vanish together
        # only at this one exactly determined pair.
        slope = separated(minor(F, H))
        y0, c0 = minor(JX, H)/slope, minor(XF, H)/slope
        separated(minor(mul(Q, hull([y0, c0])), H))
        print("Arbitrary-first rank guard:", pair, orientation)

        c = one
        f2 = mul(F, [-c, one])
        def gate(y):
            Qm = mul(Q, [-y, one])
            return det([row(f)+[N(f)] for f in
                        (R(Qm), f2, H, mul(Qm, [-c, one]))])

        g0, gp, gm = [gate(y) for y in (zero, one, -one)]
        g1, g2 = (gp-gm)/2, separated((gp+gm)/2-g0)
        if pair == 0:
            # The balanced case has the exact collision root y=1.
            assert gp.contains0()
            roots = [g0/g2]
        else:
            separated(det([row(f)+[N(f)] for f in (F, JX, XF, H)]))
            disc = g1*g1-4*g0*g2
            if disc.hi < 0:
                negatives += 1
                print("Second live 1, negative discriminant:", pair, orientation)
                roots = []
            else:
                e = square_root(disc)
                roots = [(-g1-e)/(2*g2), (-g1+e)/(2*g2)]
                separated(roots[0]-roots[1])

        for y in roots:
            Qm = mul(Q, [-y, one])
            f1 = R(Qm)
            fs = [f1, f2, H]
            factors = solve3([row(f) for f in fs], [N(f) for f in fs])
            Psi = lambda f: N(f)-dot(factors, row(f))
            s = divide(Psi(F), Psi(Qm))
            xi = divide(B(H)-s*B(f1), A(H)-s*A(f1))
            phi = lambda f: B(f)-xi*A(f)
            u = divide(phi(XF)-s*phi([zero]+Qm), phi(F)-s*phi(Qm))
            hull5 = mul(Q, hull([y, c, u]))
            v = divide(M([zero]+hull5), M(hull5))
            residual = check_frame(y, c, u, v, tau, T, Q, F, A, s, phi, 512)
            print("Second live 1:", pair, orientation, head["enclose"](y, 9), residual)
            checked += 1

        # Off the balanced rank-drop line, the normal moment row is fixed.
        if pair == 0:
            fs = [F, JX, H]
            factors = solve3([row(f) for f in fs], [N(f) for f in fs])
            Psi = lambda f: N(f)-dot(factors, row(f))
            S0 = divide(Psi([zero, zero]+Q), Psi([zero]+Q))
            xi = divide(B(H), A(H))
            phi = lambda f: B(f)-xi*A(f)
            u = divide(phi(XF), phi(F))
            separated(u-one)  # No third-live-1 solution on this branch.

            G4 = mul(Q, hull([u, one]))
            p0 = divide(S0*M([zero]+G4)-M([zero, zero]+G4), M(G4))
            e = square_root(S0*S0-4*p0)
            ys = [(S0-e)/2, (S0+e)/2]
            for y, c in (ys, ys[::-1]):
                separated(one-3*y+2*c)
                residual = check_frame(y, c, u, one, tau, T, Q, F, A, zero, phi, 4)
                print("Balanced off-line fourth live 1:", orientation,
                      head["enclose"](y, 9), head["enclose"](c, 9), residual)
                balanced_last += 1

assert checked == 8 and negatives == 1 and balanced_last == 4
print("Six universal rank guards; eight second-live-1 and four balanced residuals.")
