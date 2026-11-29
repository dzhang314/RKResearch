#!/usr/bin/env python3
"""Independent replay: enumerate by attaching one leaf anywhere."""
from functools import cache
from math import prod
from pathlib import Path
import json
import sys

LEAF = ()

@cache
def grow(t):
    new = {tuple(sorted(t + (LEAF,)))}
    for k, child in enumerate(t):
        for bigger in grow(child):
            new.add(tuple(sorted(t[:k] + (bigger,) + t[k+1:])))
    return new

layers = [{LEAF}]
for n in range(2, 11):
    layers.append(set().union(*(grow(t) for t in layers[-1])))
assert list(map(len, layers)) == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719]

@cache
def size_gamma(t):
    children = [size_gamma(u) for u in t]
    n = 1 + sum(k for k, d in children)
    return n, n * prod(d for k, d in children)

def check(path):
    data = json.loads(path.read_text())
    m, A, b = (data[key] for key in ('modulus', 'A', 'b'))
    assert len(A) == len(b) == 15 and all(len(row) == 15 for row in A)
    assert all(a % m == 0 for i, row in enumerate(A) for a in row[i:])
    assert tuple(sum(row) % m for row in A) == tuple(data['c'])
    sparse = [tuple((j, a) for j, a in enumerate(row) if a % m) for row in A]

    @cache
    def phi(t):
        factors = [action(u) for u in t]
        return tuple(prod(row[i] for row in factors) % m for i in range(15))

    @cache
    def action(t):
        x = phi(t)
        return tuple(sum(a*x[j] for j, a in row) % m for row in sparse)

    def defect(t):
        _, gamma = size_gamma(t)
        return (gamma * sum(w*x for w, x in zip(b, phi(t))) - 1) % m

    for n, layer in enumerate(layers, 1):
        for t in layer:
            assert size_gamma(t)[0] == n and defect(t) == 0, (path, n, t)
    d = defect((LEAF,) * 10)
    assert d == data['bush_defect']
    assert d * pow(d, -1, m) % m == 1
    print(f'{path.name}: 1205 conditions, strict width 15, unit order-11 defect {d} mod {m}')

if __name__ == '__main__':
    for arg in sys.argv[1:]:
        check(Path(arg))
