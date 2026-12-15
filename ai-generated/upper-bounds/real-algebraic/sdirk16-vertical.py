"""No exceptional d_3=0 fiber in the grouped SDIRK10 design. Python + SymPy."""
from functools import lru_cache
from itertools import permutations
from math import isqrt
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")

last = run_path(str(Path(__file__).with_name("sdirk16-last-gate.py")))
from witness import Ball, dot, hull, shift
m, D, det, gate, one, zero = (last[k] for k in "m D det gate one zero".split())
b, X, y, mu = (last["data"][k] for k in "b X y mu".split())
Q = (X-b)*(X-b/3)
assert not s.cancel(3*mu(Q, y)-(y-b)*(y**2-(b+3)*y+b))
minima = {}


def check(v, tag):
    assert not v.contains0(), (tag, v)
    gap = min(abs(v.lo), abs(v.hi))
    minima[tag] = min(minima.get(tag, 0), gap.bit_length()-1-Ball.bits)


def interpolate(values):
    """Coefficients in ascending order from values at consecutive integers."""
    n = len(values)
    p = [zero]*n
    for j, v in enumerate(values):
        others = [i for i in range(n) if i != j]
        row = hull([i*one for i in others])
        for i in others:
            v = v/(j-i)
        p = [x+v*h for x, h in zip(p, row)]
    return p


def check_pair(F, G):
    n, r = len(F)-1, len(G)-1
    T = [[zero]*i+F+[zero]*(r-1-i) for i in range(r)]
    T += [[zero]*i+G+[zero]*(n-1-i) for i in range(n)]

    @lru_cache(None)
    def minor(cols):
        if not cols:
            return one
        i = n+r-len(cols)
        return sum((-1)**j*T[i][k]*minor(cols[:j]+cols[j+1:])
                   for j, k in enumerate(cols) if T[i][k] is not zero)

    check(minor(tuple(range(n+r))), "Sylvester")


def equations(b, y, z, i, j):
    """The two final indices are last and penultimate, in that order."""
    a = 3+2*(b-1)/(b*b-4*b+2)
    h = hull([y, z, one, a, b])
    U = dot(m, h)
    check(U, "sample U")
    u = dot(m[1:], h)/U
    sites = [one, a, b, u]
    T = sites[i]
    H = hull([b, y])
    points = (b, y, z)
    rows = [[-shift(H, t), -shift([zero]+H, t)] for t in points]
    tail = [det([r+[t**e] for r, t in zip(rows, points)]) for e in range(5)]
    F = gate(T, tail)*U**(2*int(i == 3))/((z-b)*(z-y))

    def dt(g):
        return dot(D[1], g)-T*dot(D[0], g)

    others = [k for k in range(4) if k not in (i, j)]
    B = hull([y, z]+[sites[k] for k in others])
    if 2 in others:
        return [F, dt(B)*U**(int(i == 3)+int(3 in others))]

    # b is one of the last two sites: test both orders of sites three and four.
    K = hull([b, y, z])
    q = K+[zero]
    for k in range(4):
        q[k+1] -= K[k]/(k+1)

    def mark(f, r):
        return dot(m[1+r:], f)-T*dot(m[r:], f)

    tests = [F]
    for l, o in permutations(others):
        L = hull([y, z, sites[l]])
        mat = [[mark(f, r) for f in (q, L, B)] for r in range(2)]
        mat.append([(b-sites[o])*dt(q), b*dt(L)-dt([zero]+L), zero])
        tests.append(det(mat)*U**(3*int(i == 3)+2*int(3 in others)))
    return tests


P = s.Poly(b**3-9*b**2+18*b-6, b)
boxes = P.intervals(eps=s.Rational(1, 2**300))
assert len(boxes) == 3 and all(mult == 1 for _, mult in boxes)
count = 0
for (lo, hi), _ in boxes:
    bb = Ball(int(s.floor(lo*Ball.unit)), int(s.ceiling(hi*Ball.unit)))
    q = (bb+3)**2-4*bb
    assert q.lo > 0
    d = Ball(isqrt(q.lo*Ball.unit), isqrt(q.hi*Ball.unit)+1)
    for yy in ((bb+3+d)/2, (bb+3-d)/2):
        for i, j in permutations(range(4), 2):
            dt, db = int(i == 3), int(3 not in (i, j))
            n = 2+2*dt
            r = (3+3*dt+2*db) if 2 in (i, j) else (1+dt+db)
            values = [equations(bb, yy, k*one, i, j) for k in range(max(n, r)+1)]
            F, *gs = zip(*values)
            for g in gs:
                check_pair(interpolate(F[:n+1]), interpolate(g[:r+1]))
                count += 1
assert count == 108 and min(minima.values()) >= -127
print("Exceptional d3=0: excluded by", count, "determinants; lower exponents:", minima)
