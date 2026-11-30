"""Finite exact structural stress test, not an RK existence search.

The patterns exercise signed local pools, interleaved repeated groups,
bare triples, earlier raw relocation, h-active adjusted constants and
the coordinate identities in the strict fold. The theorem is written.
"""

from fractions import Fraction as Q
from itertools import product

N = 6
UNIT = 1
MOD = 1000000007

# (clock, is_living, h reading or nonunit h/b ratio)
KINDS = (
    [(UNIT, True, h) for h in (-1, 0, 1)]
    + [(UNIT, False, h) for h in (-1, 0, 1)]
    + [(c, True, -1) for c in (2, 3)]
    + [(c, False, h) for c in (2, 3) for h in (0, 1)]
)
BS = (-1, 2, -2, 1)
PROTECTED = ((2, Q(2), Q(-2)), (UNIT, Q(-1), Q(0)))


def data(types):
    rows = []
    for i, (clock, live, hh) in enumerate(types):
        b = Q(BS[i]) if live else Q(0)
        h = Q(hh)*b if live and clock != UNIT else Q(hh)
        rows.append((clock, b, h))
    return rows + list(PROTECTED)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def possible(rows, inds):
    """Actual two-equation local kernel has nonzero living projection."""
    lives = [i for i in inds if rows[i][1]]
    if len(lives) < 2:
        return False
    if any(not rows[i][1] and rows[i][2] for i in inds):
        return True
    if len(lives) >= 3:
        return True
    p, q = lives
    return rows[p][1]*rows[q][2] == rows[q][1]*rows[p][2]


def choose(rows, c, inds):
    lives = [i for i in inds if rows[i][1]]
    actraw = [i for i in inds if not rows[i][1] and rows[i][2]]
    p, q = lives[-2:]
    bp, hp = rows[p][1:]
    bq, hq = rows[q][1:]
    eta = [Q(0)] * N
    eta[p], eta[q] = 1/bp, -1/bq
    if c != UNIT or not hp:
        return eta, p, None, False
    assert not hq and q == N-1
    r = max(actraw, default=-1)
    d = lives[-3] if len(lives) >= 3 else -1
    if r > p or r > d:
        assert r >= 0
        eta[r] = -hp/(bp*rows[r][2])
        return eta, p, r, False
    assert d >= 0 and d > r
    bd, hd = rows[d][1:]
    eta[d] = 1/bd
    eta[p] = -hd/(bd*hp)
    eta[q] = -(1+bp*eta[p])/bq
    return eta, d, None, True


def fold_check(rows, eta, p, r):
    """Check strictness and exact intertwining on every basis input."""
    a = next(i for i, v in enumerate(eta) if v)
    A = [[Q(((i+2)*(j+3)) % 11 - 5) if j < i else Q(0)
          for j in range(N)] for i in range(N)]
    for i in range(a+1, N):
        A[i][a] -= dot(A[i], eta)/eta[a]
    assert all(dot(row, eta) == 0 for row in A)
    order = list(range(N))
    moved = r is not None and r < p
    if moved:
        assert all(not A[j][r] for j in range(p+1))
        order.remove(r)
        order.insert(order.index(p)+1, r)
    assert order[-2:] == [4, 5]
    assert all(not A[i][j] for k, i in enumerate(order) for j in order[k:])
    assert p not in (4, 5)
    keep = [i for i in order if i != p]

    def quotient(v):
        return [v[i]-v[p]*eta[i]/eta[p] for i in keep]

    def section(w):
        v = [Q(0)]*N
        for i, wi in zip(keep, w):
            v[i] = wi
        return v

    born = [quotient([row[j] for row in A]) for j in keep]
    assert all(not born[j][i] for i in range(N-1) for j in range(i, N-1))
    b = [e[1] for e in rows]
    h = [e[2] for e in rows]
    c = [e[0] for e in rows]
    for j in range(N):
        v = [Q(i == j) for i in range(N)]
        u = quotient(v)
        assert dot([b[i] for i in keep], u) == b[j]
        assert dot([h[i] for i in keep], u) == h[j]
        assert [c[i]*x for i, x in zip(keep, u)] == quotient(
            [c[i]*x for i, x in enumerate(v)])
        assert quotient([dot(row, section(u)) for row in A]) == quotient(
            [dot(row, v) for row in A])
    ones = quotient([Q(1)] * N)
    changed_h = any(h[j] and x != 1 for j,x in zip(keep, ones))
    zero_h_constant = any(h[j] and not x for j,x in zip(keep, ones))
    return moved, changed_h, zero_h_constant


valid = eligible = overlap = triple = moved = constant_at_h = zero_at_h = silent_same_later = 0
fingerprint = 1
for case_index, types in enumerate(product(KINDS, repeat=4)):
    rows = data(types)
    # Necessary fourth-tap screening: off-unit live must have nonzero h,
    # cannot share with an active raw, and its h/b agrees with live peers.
    groups = {c: [i for i in range(N) if rows[i][0] == c] for c in (1, 2, 3)}
    if any(any(rows[i][1] for i in inds)
           and any(not rows[i][1] and rows[i][2] for i in inds)
           for c, inds in groups.items() if c != UNIT):
        continue
    valid += 1
    entries = []
    lives = []
    for c, inds in groups.items():
        if not possible(rows, inds):
            continue
        eta, p, r, used_triple = choose(rows, c, inds)
        a = next(i for i, v in enumerate(eta) if v)
        assert dot([row[1] for row in rows], eta) == 0
        assert dot([row[2] for row in rows], eta) == 0
        assert all(not e or rows[i][0] == c for i, e in enumerate(eta))
        assert eta[p] and rows[p][1]
        assert not possible(rows, [i for i in inds if i > a])
        entries.append((a, eta, p, r, used_triple))
        lives.append([i for i in inds if rows[i][1]])
    if not entries:
        continue
    eligible += 1
    overlap += any(
        x[0] < y[0] < x[-1] < y[-1] or y[0] < x[0] < y[-1] < x[-1]
        for ix, x in enumerate(lives) for y in lives[ix+1:])
    a, eta, p, r, used_triple = max(entries, key=lambda item: item[0])
    assert all(not possible(rows, [i for i in inds if i > a]) for inds in groups.values())
    did_move, changed_h, zero_h_constant = fold_check(rows, eta, p, r)
    silent_same_later += any(i > a and c == rows[p][0] and not b and not h
                             for i, (c, b, h) in enumerate(rows))
    triple += used_triple
    moved += did_move
    constant_at_h += changed_h
    zero_at_h += zero_h_constant
    fingerprint = fingerprint*(case_index + 2 + a*N + p) % MOD

out = (valid, eligible, overlap, triple, moved, constant_at_h,
       zero_at_h, silent_same_later, fingerprint)
assert out == (13439, 10915, 1058, 1746, 1164, 7491, 2998, 1619, 886544060)
print(out)
