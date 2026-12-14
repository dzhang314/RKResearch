#!/usr/bin/env python3
"""Exact finite audits for UNIT-SPINE-READS.md; no external dependencies."""
from itertools import product
from math import comb, gcd, prod


def matrices(n, N):
    """Lower rows, without the zero diagonal or upper triangle."""
    rows = [list(product(range(N), repeat=k)) for k in range(n)]
    yield from product(*([u for u in row if not u or gcd(u[-1], N) == 1]
                         for row in rows))


def columns(A, N):
    """Tall columns and literal rooted sums followed by unary extensions."""
    def step(v):
        return tuple(sum(a*x for a, x in zip(row, v)) % N for row in A)

    n = len(A)
    p = [(1,)*n]
    for _ in range(n-1):
        p.append(step(p[-1]))
    levels = [[] for _ in A]
    for h in range(1, n):
        for i in range(1, h+1):
            v = tuple(x*y % N for x, y in zip(p[i], p[h]))
            for t in range(h, n):
                levels[t].append(v)
                assert v[t] == p[t][t]*p[i][h] % N and not any(v[:t])
                v = step(v)
            assert not any(v)
    assert sum(map(len, levels)) == comb(n+1, 3)
    return p, levels


def tables(n, N, unit_end=False):
    for A in matrices(n, N):
        p, levels = columns(A, N)
        for b in product(range(N), repeat=n):
            if unit_end and gcd(b[-1], N) != 1:
                continue

            def read(v):
                return sum(a*x for a, x in zip(b, v)) % N

            yield A, b, tuple(map(read, p)), [tuple(map(read, vs)) for vs in levels]


def replay():
    N = 4
    data = {n: list(tables(n, N)) for n in range(1, 4)}
    total = tall_equal = equal = 0
    for m in data:
        for n in range(1, m+1):
            for A, b, a, u in data[m]:
                paid, d = [], N
                for t in reversed(range(1, n)):
                    if gcd(d, b[t]) < d:
                        d = gcd(d, b[t])
                        paid.append(t)
                for B, c, e, v in data[n]:
                    total += 1
                    criterion = b == c+(0,)*(m-n) and all(
                        b[t]*(x-y) % N == 0 for t in range(n) for k in range(t+1)
                        for x, y in zip(A[k], B[k]))
                    tall = a == e+(0,)*(m-n)
                    adaptive = tall and all(u[t] == v[t] for t in paid)
                    fixed = tall and u[:n] == v
                    assert adaptive == fixed == criterion
                    tall_equal += tall
                    equal += adaptive
    print(f'Z/4, widths 1 <= n <= m <= 3: {total} ordered pairs, '
          f'{tall_equal} tall agreements, {equal} full-criterion agreements.')


def chart():
    N, n = 12, 3
    units = sum(gcd(x, N) == 1 for x in range(N))
    seen = set()
    for _, _, a, levels in tables(n, N, unit_end=True):
        # At n=3 the fork order is (1,1), (1,2), (2,2).
        z = a + levels[-1]
        assert gcd(prod((z[2], z[3], z[5])), N) == 1 and z not in seen
        seen.add(z)
    assert len(seen) == units**n * N**comb(n, 2)
    print(f'Z/12, width 3: all {len(seen)} admissible coordinate tuples '
          'realized exactly once.')


if __name__ == '__main__':
    replay()
    chart()
