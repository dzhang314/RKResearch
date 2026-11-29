#!/usr/bin/env python3
"""Finite exact proof: no anchored unit-gap twelve-site low reverse chart over Z[1/12!]."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import gcd, lcm, prod
import json

SMALL = (2, 3, 5, 7, 11)
LCM = 27720  # lcm(1,...,12)
INTEGRATE = [LCM // k for k in range(1, 13)]


def outside(n):
    """Prime-to-12! part of an integer; 0 is a sentinel."""
    n = abs(n)
    if n:
        for p in SMALL:
            while n % p == 0:
                n //= p
    return n


def digest(data):
    return sha256((json.dumps(data, separators=(',', ':')) + '\n').encode()).hexdigest()


def ratios():
    # Completeness is supplied by the *published count*, not by this cutoff.
    small = {n for n in range(1, 18226) if outside(n) == 1}
    triples = sorted((a, c-a, c) for c in small for a in small
                     if 2*a <= c and c-a in small and gcd(a, c) == 1)
    assert len(triples) == 190 and max(c for a, b, c in triples) == 18225
    nodes = sorted({x for a, b, c in triples for x in
                    (Q(a,c), Q(b,c), Q(c,a), Q(c,b), Q(-a,b), Q(-b,a))})
    assert len(nodes) == 1137
    for x in nodes:
        assert outside(x.numerator) == outside(x.denominator) == outside((1-x).numerator) == 1
    h1, h2 = digest(triples), digest(list(map(str, nodes)))
    assert h1 == '7116c47e6881dbe2be1dc377ea4567897016019da362d2eb28bb76d4aa285ffe'
    assert h2 == '5d8cd5ff00f798ef98163d39b6aeafc857bfba207942ffea4cefdf93051b3596'
    print('Canonical S-unit input:', len(triples), len(nodes), h1, h2)
    return nodes


def graphs(nodes):
    # Every denominator is already an S-unit, so the unreduced gap
    # cross-numerator tests the edge exactly.
    test = cache(lambda n: outside(n) == 1)
    edge = [0]*len(nodes)
    for j, x in enumerate(nodes):
        for i in range(j):
            y = nodes[i]
            if test(x.numerator*y.denominator - x.denominator*y.numerator):
                edge[i] |= 1 << j
                edge[j] |= 1 << i
    assert sum(e.bit_count() for e in edge) // 2 == 60120
    def cliques(B, n):
        if n == 0:
            yield ()
            return
        while B.bit_count() >= n:
            bit = B & -B
            B -= bit
            j = bit.bit_length()-1
            for tail in cliques(B & edge[j], n-1):
                yield (j, *tail)
    return edge, cliques


def scalar_numerators(X):
    # H_i = 27720 * I(product_{j != i} (den(x_j) T-num(x_j))).
    # Since all gaps are units, H_i and w_i are associates over S.
    p = [1]
    for x in X:
        n, d = x.as_integer_ratio()
        p = [-n*p[0]] + [d*a-n*b for a,b in zip(p,p[1:])] + [d*p[-1]]
    H = []
    for x in X:
        n, d = x.as_integer_ratio()
        v = p[-1]//d
        s = INTEGRATE[-1]*v
        for i in reversed(range(11)):
            v = (p[i+1]+n*v)//d  # exact synthetic division
            s += INTEGRATE[i]*v
        H.append(s)
    return H


@cache
def second_phases(x1, x2):
    a, b = 1-x1, 1-x2
    out = [b**3/6]
    q = b*a*a/6
    if b in (-a, 2*a) and q not in out:
        out.append(q)
    return out


def third_residual(y, h):
    # Interpolate h_i/y_i by a quadratic and use the three power equations.
    c, q = y[-1], h[-1]
    m = (c*c/2, c**3/3+q, c**4/4+3*c*q/2)
    total = Q(0)
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        u, v = y[j], y[k]
        total += (h[i]/y[i])*(u*v*m[0]-(u+v)*m[1]+m[2])/((y[i]-u)*(y[i]-v))
    return total-c*q/2


def linear(A, b):
    """Exact RREF; return base solution and entries fixed throughout the full solution space."""
    m, n = len(b), len(A[0])
    T = [[*r,t] for r,t in zip(A,b,strict=True)]
    pivots = []
    for j in range(n):
        k = len(pivots)
        p = next((i for i in range(k,m) if T[i][j]), None)
        if p is None:
            continue
        T[k], T[p] = T[p], T[k]
        v = T[k][j]
        T[k] = [a/v for a in T[k]]
        for i in range(m):
            if i != k and (v := T[i][j]):
                T[i] = [a-v*y for a,y in zip(T[i],T[k],strict=True)]
        pivots.append(j)
    if any(r[-1] for r in T[len(pivots):]):
        return None
    free = set(range(n))-set(pivots)
    x = [Q(0)]*n
    for i,j in enumerate(pivots):
        x[j] = T[i][-1]
    return x, {j:x[j] for i,j in enumerate(pivots) if not any(T[i][t] for t in free)}


def weights(X):
    # Deliberately independent of H: solve all 12 scalar moments directly.
    n = len(X)
    w, fixed = linear([[x**i for x in X] for i in range(n)], [Q(1,i+1) for i in range(n)])
    assert len(fixed) == n
    return w


def fit_G(X, w, i, j, h):
    V = X[2:]
    g = [Q(0) if x in (0,1) else 1/(x*prod(x-y for y in V if y != x)) for x in X]
    a, b = X[i], X[j]
    A, B = w[i]*(1-a)**3/(6*g[i]), w[j]*h/g[j]
    G = [v*(A+(x-a)*(B-A)/(b-a)) for x,v in zip(X,g,strict=True)]
    assert all(sum(x**n*v for x,v in zip(X,G,strict=True)) == 0 for n in range(1,9))
    return G


def row_data(prefix, X, w, G):
    W = [[w[i]*(1-X[i])**q for i in prefix] for q in range(5)]
    i, y = prefix[-1], 1-X[prefix[-1]]
    return (W[:4] + [[G[j] for j in prefix]],
            [W[1][-1], W[2][-1]/2, W[3][-1]/3+G[i],
             W[4][-1]/4+3*y*G[i]/2, y*G[i]/2])


def live_trials(X, H, J, C, keep):
    for i in J:
        a, u = X[i], 1-X[i]
        for j in range(2,12):
            if i == j:
                continue
            b, v = X[j], 1-X[j]
            for h in second_phases(a,b):
                if h == v**3/6 and j not in J:
                    continue  # a second trapezoid needs w_1 | w_j
                C['live pairs'] += 1
                # w(x)/g(x) = H_i den(x_i) / ((x_i-1) * 27720 * product den_i).
                # The (common) last two factors cancel in affine interpolation.
                A = Q(H[i]*a.denominator, a-1)*u**3/6
                B = Q(H[j]*b.denominator, b-1)*h
                slope = (B-A)/(b-a)
                for k in range(2,12):
                    if k in (i,j):
                        continue
                    c = X[k]
                    q = (A+(c-a)*slope)*(c-1)/(H[k]*c.denominator)
                    C['live triples'] += 1
                    if not third_residual((u,v,1-c),(u**3/6,h,q)):
                        keep.append((X,(i,j,k),h,q))


def audit_live(record):
    X, I, h, q = record
    w = weights(X)
    G = fit_G(X,w,*I[:2],h)
    assert G[I[-1]] == q*w[I[-1]]
    rows, bad = [], []
    prefix = (1,)
    for i in I:
        prefix += (i,)
        A,b = row_data(prefix,X,w,G)
        sol, fixed = linear(A,b)
        assert len(fixed) == len(prefix)
        assert all(sum(v*y for v,y in zip(r,sol,strict=True)) == t for r,t in zip(A,b,strict=True))
        rows.append(list(map(str,sol)))
        for j,v in fixed.items():
            p = outside(v.denominator)
            if p > 1:
                bad.append((X[i],X[prefix[j]],v,p))
    assert bad
    print('all-live W prefix:', list(map(str,X)))
    print('  reverse labels:', [str(X[i]) for i in I], 'all low rows:', rows)
    print('  first unpaid actual tap:', tuple(map(str,bad[0])))
    return (str(bad[0][2]),bad[0][3])


def audit_silent(X, J, silent):
    V = set(range(2, 12))
    w = weights(X)
    assert w[silent] == 0 and all(w[i] for i in set(range(12))-{silent})
    phases, accepted = 0, [0,0,0]
    for i in J:
        for j in V-{silent,i}:
            for h in second_phases(X[i],X[j]):
                if h == (1-X[j])**3/6 and j not in J:
                    continue
                G = fit_G(X,w,i,j,h)
                phases += 1
                # DFS over the first physical slots, requiring i,j in that order
                # as the first two live sites. Silent may be before, between or later.
                def visit(T, nlive):
                    if len(T) == 3:
                        raise AssertionError('surviving silent prefix')
                    available = V-set(T)
                    if nlive < 2:
                        available &= {silent,(i,j)[nlive]}
                    for k in sorted(available):
                        P = (*T,k)
                        s = linear(*row_data((1,*P),X,w,G))
                        if s is None or any(outside(v.denominator) > 1 for v in s[1].values()):
                            continue
                        accepted[len(P)-1] += 1
                        visit(P,nlive+int(k!=silent))
                visit((), 0)
    print('silent label:', str(X[silent]), 'live pair phases:', phases,
          'accepted first/second/third rows:', accepted)
    assert phases in (2,72) and accepted == [phases,phases,0]
    return phases


def main():
    nodes = ratios()
    edge, cliques = graphs(nodes)
    pos = {x:i for i,x in enumerate(nodes)}
    marked = Counter()
    for z in nodes:
        copies = (z,3*z/2,2*z)
        if all(x in pos for x in copies):
            a,b,c = [edge[pos[x]] for x in copies]
            n = sum(1 for _ in cliques(a & b & c, 7))
            if n:
                marked[z] = n
    assert (len(marked),sum(marked.values()),marked[Q(1,3)]) == (107,312128,18432)
    print('Scaled Boole marked meshes:', sum(marked.values()), 'scales:', len(marked),
          'original scale:', marked[Q(1,3)])

    C, live, silent = Counter(), [], []
    for ids in cliques((1<<len(nodes))-1,10):
        X = (Q(0), Q(1), *(nodes[i] for i in ids))
        H = scalar_numerators(X)
        C['meshes'] += 1
        E = [j for j,a in enumerate(H) if not a]
        # Checked, not assumed, over the entire class.
        assert not E or (len(E)==1 and E[0]>=2)
        J = tuple(i for i in range(2,12) if H[i] and H[i] % outside(H[1]) == 0)
        if E:
            C['silent meshes'] += 1
            if J:
                silent.append((X,J,E[0]))
        elif J:
            C['live meshes with first'] += 1
            C['live firsts'] += len(J)
            live_trials(X,H,J,C,live)
    assert C == {'meshes':927498, 'silent meshes':2584, 'live meshes with first':318,
                 'live firsts':987, 'live pairs':6820, 'live triples':54560}, C
    assert len(live) == 3 and len(silent) == 8
    print('Whole anchored class:', sorted(C.items()), 'live triple survivors:', len(live))
    assert [audit_live(r) for r in live] == [
        ('31640625/1526726656',13),('143/77112',17),('35/208',13)]
    assert sorted(audit_silent(*s) for s in silent) == [2,2,72,72,72,72,72,72]
    print('Remaining orderings: 0. No top equations used.')


if __name__ == '__main__':
    main()
