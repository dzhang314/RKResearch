#!/usr/bin/env python3
"""Independent exact rational Bézout in the four literal visible-ghost AA slices.

The frozen witness is checked over characteristic zero, with no modular
specialization or leading-degree assumptions on the actual tableau.
"""
from argparse import ArgumentParser
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import json
import sys


class RationalBasis:
    """Ordered v^j u^i, j=0,1 and i=0 or 0,1,2."""
    def __init__(self, dimension):
        self.dim = dimension
        self.zero = (F(0),) * dimension
        self.one = (F(1),) + self.zero[1:]

    def norm(self, p):
        p = list(p)
        while p and p[-1] == self.zero:
            p.pop()
        return p

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    def mul(self, a, b):
        n = self.dim // 2
        g = [[F(0)] * 3 for _ in range(2*n - 1)]
        for i, j in product(range(self.dim), repeat=2):
            g[i//2 + j//2][i%2 + j%2] += a[i] * b[j]
        for row in g:
            row[0] += row[2]
            row[1] += 2 * row[2]
        if n == 3:
            for i in range(4, 2, -1):
                for j in range(2):
                    g[i-1][j] += 3 * g[i][j]
                    g[i-2][j] -= F(3, 4) * g[i][j]
                    g[i-3][j] -= F(1, 2) * g[i][j]
        return tuple(g[i][j] for i in range(n) for j in range(2))

    @lru_cache(None)
    def inv(self, a):
        assert a != self.zero
        if self.dim == 2:
            x, y = a
            det = x * (x + 2*y) - y*y
            return ((x + 2*y) / det, -y / det)
        n = self.dim
        m = [[None] * (n + 1) for _ in range(n)]
        for i in range(n):
            e = tuple(F(int(j == i)) for j in range(n))
            for j, t in enumerate(self.mul(a, e)):
                m[j][i] = t
            m[i][-1] = F(int(i == 0))
        for i in range(n):
            j = next(j for j in range(i, n) if m[j][i])
            m[i], m[j] = m[j], m[i]
            t = m[i][i]
            m[i] = [x/t for x in m[i]]
            for j in range(n):
                if i != j and m[j][i]:
                    t = m[j][i]
                    m[j] = [x-t*y for x, y in zip(m[j], m[i])]
        return tuple(row[-1] for row in m)


def scales(clean):
    ac = (128 if clean else 2) * 2
    return 5040 * 36 * ac, 5040**3 * 36 * ac**3


def input_rows(r):
    sys.path.insert(0, str(r / "strict-sdirk7-eight-real-visible-ghost"))
    from causal import causal, exact_coeffs, s, z, u
    q, p = causal('A', 'A')
    assert min(t[0] for t, _ in s.Poly(q, z).terms()) == 0
    assert min(t[0] for t, _ in s.Poly(p, z).terms()) == 0
    for k in range(4):
        cl = k == 3
        d = 6 if cl else 2
        q0, p0 = (q, p) if cl else (q.subs(z, 2+k*u), p.subs(z, 2+k*u))
        A, B = ([tuple(F(int(x.p), int(x.q)) for x in r) for r in exact_coeffs(e, z if cl else u, d)]
                for e in (q0, p0))
        assert (len(A)-1, len(B)-1) == [(3, 9), (9, 23), (9, 23), (6, 14)][k]
        yield k, cl, RationalBasis(d), A, B


def make(r):
    out = []
    for k, cl, K, A, B in input_rows(r):
        from certify import bezout
        C, D = bezout(K, A, B)
        aq, ap = scales(cl)
        den = lambda c, polar: [[x/(polar * 4**(i//2)) if cl else x/polar
                                 for i, x in enumerate(row)] for row in c]
        C, D = den(C, aq), den(D, ap)
        N = lcm(*(x.denominator for row in C+D for x in row))
        assert N > 0
        store = lambda a: [[[int(N*row[j]), int(N*row[j+1])] for j in range(0, len(row), 2)]
                           for row in a]
        out.append(dict(k=k, clean=cl, norm=N, qWeight=store(C), pWeight=store(D)))
    return out


def verify(r, data):
    assert [row['k'] for row in data] == list(range(4))
    for (k, cl, K, A, B), src in zip(input_rows(r), data):
        from certify import plus, times
        assert src['clean'] == cl and src['norm'] > 0
        aq, ap = scales(cl)
        read = lambda row, sc: [[F(x * sc * (4**i if cl else 1)) for i, a in enumerate(t) for x in a]
                                for t in row]
        C, D = read(src['qWeight'], aq), read(src['pWeight'], ap)
        expect = [(F(src['norm']),) + K.zero[1:]]
        assert plus(K, times(K, A, C), times(K, B, D)) == expect
        print(f'slice {k}: {len(A)-1}/{len(B)-1} exact; {len(C)}/{len(D)} cofactor lengths; '
              f'{len(str(src["norm"]))} norm digits', flush=True)


def lean(data):
    out = ['module', 'public import SDIRKSevenVisibleGhostExactProgram', '',
           '@[expose] public section', 'namespace RKResearch.Certified.MixedResidue.AAFour', '']
    for i, src in enumerate(data):
        out += [f'def ghostExact{i} : VisibleGhostExact where']
        for field in ['norm', 'qWeight', 'pWeight']:
            out += [f'  {field}:={json.dumps(src[field])}']
        out += ['']
    out += ['end RKResearch.Certified.MixedResidue.AAFour', 'end', '']
    return '\n'.join(out)


if __name__ == '__main__':
    a = ArgumentParser(__doc__)
    a.add_argument('research', type=Path)
    a.add_argument('data', type=Path)
    a.add_argument('lean', type=Path, nargs='?')
    a.add_argument('--verify', action='store_true')
    c = a.parse_args()
    if c.verify:
        data = json.loads(c.data.read_text())
        verify(c.research, data)
        if c.lean is not None:
            assert c.lean.read_text() == lean(data)
    else:
        data = make(c.research)
        verify(c.research, data)
        c.data.write_text(json.dumps(data, separators=(',', ':')) + '\n')
        if c.lean is not None:
            c.lean.write_text(lean(data))
