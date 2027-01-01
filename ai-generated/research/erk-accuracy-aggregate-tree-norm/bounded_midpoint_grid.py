"""Exact arithmetic audit for rounded reciprocal midpoint grids.

The associated tableau is constructed by midpoint_extrapolation from
compare_high_order; this file never materializes the possibly huge matrix.
"""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json


def weights(js):
    ss = [j*j for j in js]
    assert len(set(ss)) == len(js)
    return [Q(x**(len(js)-1), prod(x-y for y in ss if y != x)) for x in ss]


def grid(r, L):
    assert r >= 1 and L >= 2
    M = 8*r*r
    return tuple((M+i-1)//i for i in range(1, r+1)) + (L*M,)


def merged_norm(js, w):
    origin = [v/(4*j) for j, v in zip(js, w)]
    return sum(abs(v)-abs(a) for v, a in zip(w, origin))+abs(sum(origin))


def verify(r, L):
    js = grid(r, L)
    assert all(js[i] > js[i+1] for i in range(r-1))
    base = weights(js[:-1])
    assert max(map(abs, base)) < 4
    w = weights(js)
    # Rational upper bound from the proof; genuine tableau cancellation
    # cannot exceed the branch-weight norm.
    norm = sum(map(abs, w))
    merged = merged_norm(js, w)
    assert 1 <= merged <= norm <= 1+Q(24, L*L)
    assert sum(w) == 1
    # Direct independent power-moment checks for moderate orders.
    if r <= 19:
        for k in range(r+1):
            assert sum(v*Q(1, (2*j)**2)**k for j, v in zip(js,w)) == (k == 0)
    return dict(order=2*(r+1), L=L, stages=1+2*sum(js),
                branch_l1=float(norm), merged_l1=float(merged),
                max_base_weight=float(max(map(abs, base))),
                direct_moments_checked=r+1 if r <= 19 else 0)


if __name__ == "__main__":
    out = []
    for r in (1, 2, 3, 5, 9, 19, 49, 99, 199):
        for L in sorted({2, max(2, r.bit_length())}):
            row = verify(r, L)
            out.append(row)
            print(row, flush=True)
    Path(__file__).with_name("bounded-midpoint-grid.json").write_text(json.dumps(out, indent=2)+"\n")
