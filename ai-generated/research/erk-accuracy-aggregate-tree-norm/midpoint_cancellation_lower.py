"""Exact lower certificates for merged-origin midpoint extrapolation."""
from fractions import Fraction as Q
from itertools import combinations
from bounded_midpoint_grid import weights, merged_norm, grid


def cheb(d, x):
    a, b = Q(1), x
    for _ in range(d):
        a, b = b, 2*x*b-a
    return a


def verify(js):
    js = sorted(js)
    m = len(js)
    w = weights(js)
    K, B = sum(map(abs, w)), merged_norm(js, w)
    assert B > 1 and B-1 >= Q(3, 4)*(K-1)
    for t in range(1, m):
        a, b = Q(1, js[-1]**2), Q(1, js[t-1]**2)
        d = m-t
        z = (b+a)/(b-a)
        c = cheb(d, z)
        assert K >= c >= 1+d*d*(z-1)
        assert (B-1)*(js[-1]**2-js[t-1]**2) >= Q(3, 2)*d*d*js[t-1]**2
        # Direct certificate evaluation and paid moment identity.
        if m <= 10:
            v = []
            for j in js:
                x = Q(1, j*j)
                p = cheb(d, (b+a-2*x)/(b-a))
                for l in js[:t-1]:
                    p *= 1-l*l*x
                assert abs(p) <= 1
                v.append(p)
            assert sum(a*b for a,b in zip(w,v)) == c
    return m-1


if __name__ == "__main__":
    checks = 0
    for m in range(2, 8):
        for js in combinations(range(1, 13), m):
            checks += verify(js)
    for r in (9, 19, 49, 99):
        for L in (2, 8, 32):
            checks += verify(grid(r, L))
    print(checks, "exact lower certificates verified")
