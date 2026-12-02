#!/usr/bin/env python3
"""Joint original p3/p4/p5 coefficient determinant after one retained late root."""
import ast
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path

here = Path(__file__).resolve().parent
source = "dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins = dict(s.split("\t") for s in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots_of_sources = tuple(Path(v) for v in environ.get(
    "RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
base = next(r/source for r in roots_of_sources if (r/source/"SHA256SUMS").is_file()
            and sha256((r/source/"SHA256SUMS").read_bytes()).hexdigest() == pins[source])
src = ast.parse((base/"gate.py").read_text())
assert isinstance(src.body[-1], ast.For)
src.body.pop()
exec(compile(src, str(base/"gate.py"), "exec"))

from math import lcm

def subset_det(M):
    n = len(M)
    D = tuple(lcm(*(Q(v).denominator for v in row)) for row in M)
    A = tuple(tuple(int(Q(v)*d) for v in row) for row,d in zip(M,D))
    dp = [1] + [0]*((1<<n)-1)
    for m in range(1,1<<n):
        j = m.bit_count()
        rest = m
        k = 0
        v = 0
        while rest:
            bit = rest & -rest
            i = bit.bit_length()-1
            v += (-1)**(j-1-k)*A[j-1][i]*dp[m ^ bit]
            rest ^= bit
            k += 1
        dp[m] = v
    return red(Q(dp[-1], prod(D)))

for p in (1237, 1361, 202751, 202987):
    assert p > 13 and 429 % p and all(p % a for a in range(2,isqrt(p)+1))
    roots = tuple(t for t in range(p) if at(D,t) % p == 0)
    assert len(roots) == 6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*c) for c in hull(roots)) == tuple(c % p for c in D)
    rows = []
    for rho,tau,v in permutations(roots,3):
        marks5 = tuple(t for t in roots if t != rho)
        marks4 = tuple(t for t in marks5 if t != tau)
        marks3 = tuple(t for t in marks4 if t != v)
        H3 = hull(marks3+(1,))
        H4 = hull(marks4+(1,))
        H5 = hull(marks5+(1,))
        J3 = {t: primitive(H3,t)-primitive(H3,1) for t in marks4}
        J4 = {t: primitive(H4,t)-primitive(H4,1) for t in marks5}
        J5 = {t: primitive(H5,t)-primitive(H5,1) for t in marks5}
        M = tuple(tuple(J4[t]*t**i for i in range(4)) +
                  tuple(-J5[t]*t**i for i in range(3)) + (0,0)
                  for t in marks5) + tuple(
                  (0,0,0,0) + tuple(J3[t]*t**i for i in range(3)) +
                  tuple(-J4[t]*t**i for i in range(2)) for t in marks4)
        value = subset_det(M) if direct else det(M)
        assert value, (p,rho,tau,v)
        rows.append(value)
    assert len(rows) == 120
    print(p, "120 ordered three-cut systems; determinant product",
          prod(rows)%p)
