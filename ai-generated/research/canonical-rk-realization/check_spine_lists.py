#!/usr/bin/env python3
"""Replay the fixed-list witnesses on literal trees, independent of output choice."""
from math import gcd, prod
from minimal_check import tree_data


def signatures(trees):
    heights, defects = [], []
    for children in trees:
        labels = frozenset(1+heights[c] for c in children)
        heights.append(max(labels, default=0))
        bad = set().union(*(defects[c] for c in children))
        if len(labels) > 1:
            bad.add(labels)
        defects.append(bad)
    return heights, defects


def replay(trees, heights, defects, N, lam, pair=None):
    d = len(lam)
    K = [[1]+[lam[j] if r == j else 0 for j in range(1, d)] for r in range(d)]
    if pair:
        i, h = pair
        K[h][i] = 1
    # Solve the actual matrix rows A K = K S by triangular substitution.
    A = []
    for row in K:
        w = row[1:]+[0]
        for j in reversed(range(d)):
            w[j] = (w[j]-sum(w[k]*K[k][j] for k in range(j+1, d))) * pow(K[j][j], -1, N) % N
        assert not any(w[len(A):]) and (not A or gcd(w[len(A)-1], N) == 1)
        A.append(w)

    extension, coef = [], []
    for ch, s, bad in zip(trees, heights, defects):
        v = [prod(extension[c][r] for c in ch) % N for r in range(d)]
        extension.append([sum(a*x for a, x in zip(row, v)) % N for row in A])
        z = 0
        if s < d and (not bad or (pair and bad == {frozenset(pair)})):
            z = (prod(coef[c] for c in ch)*lam[s]**max(len(ch)-1, 0)) % N
        coef.append(z)
        # Testing the entire vector also tests every possible output row.
        assert v == ([row[s]*z % N for row in K] if s < d else [0]*d)


if __name__ == '__main__':
    trees, _, _ = tree_data(9)
    heights, defects = signatures(trees)
    tags = {(s, tuple(sorted(next(iter(bad))))) for s, bad in zip(heights, defects)
            if len(bad) == 1}
    for N in (2, 3, 4, 12):
        units = [x for x in range(N) if gcd(x, N) == 1]
        for d in range(1, 6):
            replay(trees, heights, defects, N, [1]*d)
            replay(trees, heights, defects, N, [units[i % len(units)] for i in range(d)])
            for h in range(2, d):
                for i in range(1, h):
                    assert all((t, (i, h)) in tags for t in range(h, d))
                    replay(trees, heights, defects, N, [1]*d, (i, h))
    print(f'{len(trees)} trees through order 9: profiles verified at widths 1..5 mod 2,3,4,12.')
