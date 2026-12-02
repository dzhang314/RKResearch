#!/usr/bin/env python3
"""Exact nonconsecutive two-comparison repair, including a folded prototype."""
from fractions import Fraction as Q
from functools import cache


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def vec(a, n=9):
    return [Q(a.get(i+1, 0)) for i in range(n)]


def profile(A, t):
    p = [Q(1)]*len(A)
    for child in t:
        v = profile(A, child)
        p = [x*dot(row, v) for x, row in zip(p, A)]
    return p


def tree_bank(limit):
    counted = [(1, ())]
    for n in range(2, limit+1):
        cat = tuple(counted)

        @cache
        def forests(remain, start):
            if remain == 0:
                return [()]
            out = []
            for m in range(start, len(cat)):
                size, t = cat[m]
                if size <= remain:
                    out += [(t,)+f for f in forests(remain-size, m)]
            return out

        counted += [(n, t) for t in forests(n-1, 0)]
    return counted


def original(b4, b7):
    l = vec({1: Q(5, 8), 2: -1, 3: Q(3, 8)})
    row2 = vec({1: Q(1, 4)})
    row5 = vec({1: Q(9, 35), 3: Q(1, 5), 4: Q(1, 7)})
    A = [vec({}), row2, vec({1: Q(1, 6), 2: Q(1, 2)}),
         [a+v for a, v in zip(row2, l)], row5,
         vec({1: Q(1, 9), 3: Q(1, 7), 4: -Q(1, 8), 5: Q(1, 4)}),
         [a-2*v for a, v in zip(row5, l)],
         vec({1: -Q(1, 3), 4: Q(1, 3), 6: Q(1, 4), 7: Q(1, 6)})]
    c = [sum(row) for row in A]
    b = [Q(1, 7), Q(2, 9), -Q(1, 8), b4, Q(1, 6), Q(3, 10), b7, Q(2, 11)]
    b += [dot(b, [1-2*x for x in c])]
    assert b[-1]
    A += [[(b[i]*(1-c[i])-sum(b[j]*A[j][i] for j in range(i+1, 8)))/b[-1]
           for i in range(8)]+[Q(0)]]
    c += [sum(A[-1])]
    assert c[-1] == 1
    assert [dot(b, col) for col in zip(*A)] == [b[i]*(1-c[i]) for i in range(9)]
    assert c[1] == c[3] and c[4] == c[6] and A[4][3]
    assert dot(l, [Q(1)]*9) == dot(l, c) == 0
    return A, b, c, l


def make(A, b, c, ell):
    j_to_i = {3: 1, 6: 4}  # zero-based 4→2, 7→5
    keep = [i for i in range(9) if i not in j_to_i]
    proto = 4
    earlier = keep[:-1]
    index = {i: r for r, i in enumerate(earlier)}
    hi, ti = len(earlier), len(earlier)+1
    n = ti+1

    def fold(row):
        result = [Q(0)]*n
        for i, v in enumerate(row):
            target = j_to_i.get(i, i)
            result[ti if target == 8 else index[target]] += v
        return result

    proof_rows = [fold(A[j]) for j in earlier]
    proto_fold = proof_rows[index[proto]]
    assert proto_fold[index[1]] == A[proto][1]+A[proto][3]
    assert proto_fold[index[1]] != A[proto][1]
    A0 = proof_rows+[proto_fold[:], fold(A[8])]
    b0 = fold(b)
    omega = Q(3, 13)
    b0[index[proto]] -= omega
    b0[hi] += omega
    gap = 1-c[proto]
    tau = omega*gap/b[8]
    A0[ti][index[proto]] -= tau
    A0[ti][hi] += tau
    q = fold(ell)
    assert q[hi] == q[ti] == 0 and sum(q) == 0
    d0 = b[3]-2*b[6]
    d1 = b[3]*(1-c[3])-2*b[6]*(1-c[6])
    alpha = d1/(omega*gap)
    epsilon = (d0-omega*alpha)/b[8]
    A0[hi] = [x+alpha*v for x, v in zip(A0[hi], q)]
    A0[ti] = [x+epsilon*v for x, v in zip(A0[ti], q)]
    assert all(A0[i][j]==0 for i in range(n) for j in range(i,n))
    assert [sum(x) for x in A0] == [c[i] for i in earlier]+[c[proto], c[8]]
    return A0, b0, (d0 != 0, d1 != 0)


trees = tree_bank(5)
assert len(trees) == 17
for b4, b7, expected in (
    (Q(2, 5), -Q(1, 3), (True, True)),
    (Q(4, 5), Q(2, 5), (False, True)),
    (Q(16, 15)*Q(2, 5), Q(2, 5), (True, False)),
    (Q(0), Q(0), (False, False)),
):
    A, b, c, ell = original(b4, b7)
    M, B, guard = make(A, b, c, ell)
    assert guard == expected
    for size, t in trees:
        v = profile(A, t)
        if size <= 3:
            assert v[1] == v[3] and v[4] == v[6]
        assert dot(b, v) == dot(B, profile(M, t)), (guard, t)
print("EXACT: 4 × 17 weights; arbitrary omissions 4,7; folded prototype 5 reads old 4")
