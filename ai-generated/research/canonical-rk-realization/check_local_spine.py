#!/usr/bin/env python3
"""Exact replay: local output basis, prime-power rings, independent of Lean."""
from itertools import product
from math import gcd
from random import Random
from check_spine_reads import columns as fixed_columns, matrices


def choose(b, N):
    """N prime power. Scan from the right; zero tails pay nothing."""
    tests, best, t = [], N, None
    for h in reversed(range(1, len(b))):
        d = gcd(N, b[h])
        if d < best:
            best, t = d, h
        if t is not None:
            tests.extend((t, h, i) for i in range(1, h+1))
    return tests


def dot(a, v, N):
    return sum(x*y for x, y in zip(a, v)) % N


def columns(A, N):
    p, levels = fixed_columns(A, N)
    forks = {}
    for t, level in enumerate(levels):
        labels = ((t,h,i) for h in range(1,t+1) for i in range(1,h+1))
        forks.update(zip(labels, level, strict=True))
    return p, forks

def audit(b, A, B, N, PA, PB):
    tests = choose(b, N)
    p, F = PA
    q, G = PB
    # Condition on tall agreement: these are all the remaining pairs,
    # since triangular back-substitution gives a unique matching c.
    c = [0]*len(b)
    for j in reversed(range(len(b))):
        c[j] = (dot(b, p[j], N)-dot(c, q[j], N))*pow(q[j][j], -1, N) % N
        assert dot(b, p[j], N) == dot(c, q[j], N)
    passes = all(dot(b, F[k], N) == dot(c, G[k], N) for k in tests)
    full = list(b) == c and all(b[r]*(u-v) % N == 0 for r in range(len(b))
          for h in range(1, r+1) for u, v in zip(A[h], B[h]))
    assert passes == full, (N, b, A, c, B, tests)
    return int(full)


def exhaustive(n, N):
    bank = [(A, columns(A, N)) for A in matrices(n, N)]
    return [audit(b, A, B, N, P, Q) for b in product(range(N), repeat=n)
            for A, P in bank for B, Q in bank]


def trials(rng, n, p, a):
    N = p**a
    units = [x for x in range(N) if x % p]
    def matrix():
        return ((),)+tuple(tuple(rng.randrange(N) for _ in range(i-1))
                   +(rng.choice(units),) for i in range(1, n))
    # Mix zero tails, strict valuation jumps, ties and a consistent base.
    vals = [rng.randrange(a+1) for _ in range(n-1)]
    if rng.randrange(2):
        vals.sort()
    b = [0]+[rng.choice(units)*p**v % N for v in vals]
    b[0] = (1-sum(b)) % N
    A, B = matrix(), matrix()
    P = columns(A, N)
    yield audit(b, A, B, N, P, columns(B, N))
    # Perturb A both inside the common annihilator and just outside it.
    for extra in (0, 1):
        C = [()]
        for h in range(1, n):
            f = N//gcd(N, *b[h:])
            if extra and f > 1:
                f //= p
            row = tuple((x+f*rng.randrange(N)) % N for x in A[h])
            C.append(row if row[-1] % p else row[:-1]+A[h][-1:])
        ok = audit(b, A, C, N, P, columns(C, N))
        assert extra or ok
        yield ok


if __name__ == '__main__':
    assert choose([2,1,2,4], 8) == [(3,3,1),(3,3,2),(3,3,3),(2,2,1),(2,2,2),(1,1,1)]
    assert choose([0,2,6,4], 8)[-1] == (2,1,1)
    # Testing h=1 only at the highest index (not the least valuation)
    # misses the entire discrepancy of this consistent pair modulo four.
    A, B, b, c = ((),(1,),(0,1)), ((),(3,),(0,1)), (2,1,2), (0,3,2)
    P, Q = columns(A, 4), columns(B, 4)
    assert all(dot(b,p,4) == dot(c,q,4) for p,q in zip(P[0], Q[0]))
    assert {k for k in P[1] if dot(b,P[1][k],4) != dot(c,Q[1][k],4)} == {(1,1,1)}
    assert not audit(b, A, B, 4, P, Q)
    print('Valuation and last-index selections pass; adversarial missed fork (1,1,1).')
    sample = exhaustive(3, 4)
    print(f'Z/4 width 3: all {len(sample)} tall-matched pairs, {sum(sample)} full agreements.')
    rng = Random(314159)
    sample = [x for p, a in ((2,3),(2,5),(3,2),(3,4),(5,3)) for n in range(2,7)
              for _ in range(20) for x in trials(rng, n, p, a)]
    print(f'Z/8,32,9,81,125 widths 2..6: {len(sample)} matched pairs, '
          f'{sum(sample)} full agreements.')
