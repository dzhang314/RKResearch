#!/usr/bin/env python3
"""Exact F193 rank certificate for one frozen order-nine seed's pure +3 lift."""
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import gzip
import json
import sys

p, q, z = 193, 143, 172
raw = gzip.decompress(Path(sys.argv[1]).read_bytes())
assert sha256(raw).hexdigest() == '824794a915237949399e5a13d270235c8a8bb07c18bb674e612da890115dda40'
data = json.loads(raw)


def horner(xs, t):
    out = 0
    for x in reversed(xs):
        out = (out*t+x) % p
    return out


D8, C3 = data['field']
assert not horner(D8, q) and not horner(C3, z)
def read(A):
    return horner([horner(a[1:], q)*pow(a[0], -1, p) % p for a in A], z)


blocks = [list(map(read, b)) for b in data['clock_blocks']]
assert list(map(len, blocks)) == [1, 2, 2, 1, 2, 2, 2, 1]
N = [list(map(read, row)) for row in data['N']]
n = 13
assert len(N) == n and all(len(row) == n for row in N)
assert (7*q+2) % p
assert all(len(b) == 1 or (b[1]**2-4*b[0]) % p for b in blocks)


def unit():
    return [a for b in blocks for a in ([1] if len(b) == 1 else [1, 0])]


def act(v):  # A/gamma = I+N
    return [(v[i]+dot(row, v)) % p for i, row in enumerate(N)]


def product(u, v):
    out, i = [], 0
    for b in blocks:
        if len(b) == 1:
            out += [u[i]*v[i] % p]
        else:
            P, S = b
            a, b0 = u[i:i+2]
            c, d = v[i:i+2]
            out += [(a*c-P*b0*d) % p, (a*d+b0*c+S*b0*d) % p]
        i += len(b)
    return out


def dot(u, v):
    return sum(a*b for a, b in zip(u, v)) % p


def addrow(rows, v):
    for j, row in rows.items():
        v = [(a-v[j]*b) % p for a, b in zip(v, row)]
    j = next((j for j, a in enumerate(v) if a), None)
    if j is None:
        return
    rows[j] = [a*pow(v[j], -1, p) % p for a in v]


x = act(unit())
assert x == [a for b in blocks for a in ([(1+b[0]) % p] if len(b) == 1 else [1, 1])]
powers = [unit()]
for k in range(9):
    powers.append(product(x, powers[-1]))
D = {j: [(j*a-b) % p for a, b in zip(act(powers[j-1]), powers[j])]
     for j in (2, 3, 4)}
tests = ([D[2]] + [product(D[3], powers[i]) for i in range(3)]
         + [product(D[4], powers[i]) for i in range(6)]
         + [product(D[4], D[4])])
rows = {}
for v in tests:
    addrow(rows, v)
assert len(rows) == 11
basis = []
for j in range(n):
    if j not in rows:
        u = [int(i == j) for i in range(n)]
        for k, row in reversed(rows.items()):
            u[k] = -dot(u, row) % p
        assert all(not dot(u, v) for v in tests)
        basis.append(u)
assert len(basis) == 2
print('11 independent C(4) identities on the frozen thirteen; old-weight plane dimension 2')

# Residual moment (coefficient of the target mass m, old weights a,b).
M = [((7*q+2)**i*pow(i+1, -1, p) % p,
      -dot(basis[0], f) % p, -dot(basis[1], f) % p)
     for i, f in enumerate(powers)]
monomials = [(i, j, 4-i-j) for i in range(5) for j in range(5-i)]
exponents = {key: j for j, key in enumerate(monomials)}
perms = [(pi, (-1)**sum(pi[i] > pi[j] for j in range(4) for i in range(j)))
         for pi in permutations(range(4))]
rows = {}
for I in combinations(range(5), 4):
    for J in combinations(range(6), 4):
        v = [0]*len(monomials)
        for pi, s in perms:
            coeff = {(0, 0, 0): s}
            for i, j in zip(I, pi):
                out = {}
                for e, b in coeff.items():
                    for k, a in enumerate(M[i+J[j]]):
                        t = tuple(x+(k == l) for l, x in enumerate(e))
                        out[t] = (out.get(t, 0)+a*b) % p
                coeff = out
            for e, b in coeff.items():
                k = exponents[e]
                v[k] = (v[k]+b) % p
        addrow(rows, v)
assert len(rows) == len(monomials) == 15
print('4x4 residual-moment minors span all 15 ternary quartics; no <=3-node residual')
