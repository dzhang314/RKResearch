#!/usr/bin/env python3
"""Exact generic no-mask closure for the complementary old-clock pair."""
from pathlib import Path
from runpy import run_path

assert __debug__
base = Path(__file__).resolve().parent
p = run_path(str(base / "sdirk16-nonsparse-complementary-old-pair.py"))
Ball, K, one, zero, M, hull, mul, add, scale, peval, RT, sep, margin, cover = (
    p[k] for k in ("Ball", "K", "one", "zero", "M", "hull", "mul", "add",
                   "scale", "peval", "RT", "sep", "margin", "cover")
)
mom = p["prior"]["moments"]
R0, R1, R2 = (p["prior"][k] for k in ("R0", "R1", "R2"))

def sub(f, g):
    return add(f, scale(g, -1))

def prod(*fs):
    f = [one]
    for g in fs:
        f = mul(f, g)
    return f

# Outside coefficients are in X; inside coefficients are in a.
def xmul(f, g):
    out = [[zero] for _ in range(len(f) + len(g) - 1)]
    for i, u in enumerate(f):
        for j, v in enumerate(g):
            out[i + j] = add(out[i + j], mul(u, v))
    return out

def xhull(roots):
    out = [[one]]
    for u in roots:
        out = xmul(out, [scale(u, -1), [one]])
    return out

def xm(f, j=0):
    return add(*(scale(u, mom[i + j]) for i, u in enumerate(f)))

def xdelta(f, j):
    return add(*(scale(u, mom[i + j + 1] / (i + 1) - mom[i + j])
                 for i, u in enumerate(f)))

def xev(f, x):
    r = [zero]
    for c in f[::-1]:
        r = add(mul(r, x), c)
    return r

def ev(f, x):
    return xev([[c] for c in f], x)

def derivative(f):
    return [i * c for i, c in enumerate(f) if i]

def verify():
    a, b, w = [zero, one], [4 * one, -one], [one / 3, 2 * one / 3]
    old = [[one], a, b]
    s = add(scale(mul(a, b), one / 2), [-one])
    Q = xhull(old)
    Qw = xmul(Q, xhull([w]))
    E0, E1 = (xdelta(Qw, j) for j in (0, 1))
    assert len(E0) == len(E1) == 4
    sep(E0[-1]); sep(E1[-1])
    rows = lambda F: [[zero] * k + F[::-1] + [zero] * (2-k)
                      for k in range(3)]
    d = p["prior"]["det"](rows(E0) + rows(E1))
    assert margin(d) > Ball.unit // 2**18

    t = [scale(E1, -1), E0]            # E0(X-T)
    N = xmul(Qw, t)
    U, B = xm(N, 1), xm(N)
    tail = xmul(t, [scale(U, -1), B])   # E0 B (X-T)(X-tau)
    Dw = xm(xmul(Q, tail))
    H = add(mul(sub([5 * one], w), s), scale(sub(w, [one]), -2))
    Ha = add(mul(sub([5 * one], a), s), scale(sub(a, [one]), -2))
    G2 = add(scale(s, 3), mul(sub(sub(a, w), [2 * one]), Ha))
    Vand = prod(sub(a, [one]), sub(b, [one]), sub(b, a))
    divs = [sub(b, a), sub([one], b), sub(a, [one])]
    CE0, CE1, CE2 = mul(E0, E0), mul(E0, E1), mul(E1, E1)

    JQ = [[zero]] + [scale(c, one / (i + 1)) for i, c in enumerate(Q)]
    JXK = [zero, zero, -one / 2, 2 * one / 3, -one / 8]
    JK = [zero, -one, one, -one / 6]
    sum2 = [zero]
    RR, LL = [], []
    for i, x in enumerate(old):
        other = [y for j, y in enumerate(old) if i != j]
        Ni = xm(xmul(xhull(other), tail))
        Ri = add(mul(CE0, ev(R0, x)), mul(CE1, ev(R1, x)), mul(CE2, ev(R2, x)))
        gstar = scale(s, 2) if i == 0 else [one]
        Qiw = prod(*(sub(w, y) for y in other))
        Kdd = add([2 * one], scale(add(w, x), -one / 2))
        br = sub(prod(Dw, gstar, Qiw),
                 mul(H, add(mul(s, Ni), prod(Dw, gstar, Kdd))))
        sum2 = add(sum2, prod(divs[i], Ri, br))
        Jf = add(mul(H, sub(ev(JXK, x), mul(a, ev(JK, x)))),
                 mul(sub(a, w), xev(JQ, x)))
        Li = sub(Jf, prod(H, sub(x, a), ev(K, x)))
        RR.append(Ri)
        LL.append(Li)

    G = sub(scale(prod(s, Vand, Dw, RR[1]), 3), mul(G2, sum2))
    assert len(G) <= 33
    cuts = []
    for j, degree, collision, count in ((0, 14, 1, 4), (2, 17, 2, 9)):
        F = sub(mul(LL[j], RR[1]), mul(LL[1], RR[j]))
        assert all(x.contains0() for x in F[degree + 1:])
        F = F[:degree + 1]  # exact degree bounds are proved before the replay
        boxes = cover(F, 110)
        assert len(boxes) == count
        v = Ball.fromval(collision)
        exact = [u for u in boxes if u.lo <= v.lo and v.hi <= u.hi]
        assert len(exact) == 1
        sep(peval(derivative(F), exact[0]))  # a known exact collision root
        cuts.extend(peval(G, u) for u in boxes if u is not exact[0])
    assert len(cuts) == 11 and min(map(margin, cuts)) > Ball.unit // 64
    print("Generic no-mask closure: Sylvester pivot, 4+9 boxes, 2 exact collisions and 11 cuts; margin > 2^-6.")

if __name__ == "__main__":
    verify()
