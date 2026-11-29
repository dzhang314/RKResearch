#!/usr/bin/env python3
"""Exact degree-preserving split-prime replay, Python standard library only."""
from itertools import permutations
from math import prod

P = 181
X = (52, 81, 91, 101, 130)
D = (-1, 20, -120, 300, -330, 132)
I = range(5)


def inv(x):
    return pow(x % P, -1, P)


def trim(p):
    p = [x % P for x in p]
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(a, b):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] += x
    return trim(c)


def scale(a, x):
    return trim(c * x for c in a)


def mul(a, b):
    if not a or not b:
        return ()
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def pp(a):
    r = (1,)
    for b in a:
        r = mul(r, b)
    return r


def ps(a):
    r = ()
    for b in a:
        r = add(r, b)
    return r


def rem(a, b):
    assert b
    d = inv(b[-1])
    while len(a) >= len(b):
        n = len(a)-len(b)
        a = add(a, (0,)*n + scale(b, -a[-1]*d))
    return a


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return scale(a, inv(a[-1])) if a else ()


def diag_hull(indices, i):
    return prod(X[i]-X[j] for j in indices if i != j) % P


def fixed_data():
    assert D[-1] % P != 0
    assert tuple(x for x in range(P)
                 if sum(c*pow(x,k,P) for k,c in enumerate(D)) % P == 0) == X
    assert 0 not in X and 1 not in X
    assert mul((D[-1],), pp([(-x,1) for x in X])) == trim(D)
    H = [diag_hull(I,i) for i in I]
    W, J = [], [[0]*5 for _ in I]
    for j in I:
        F = pp([(-X[z],1) for z in I if z != j])
        W.append(sum(c*(inv(k+2)-inv(k+3)) for k,c in enumerate(F))
                 *inv(X[j]*(1-X[j])*H[j]) % P)
        for i in I:
            J[i][j] = (sum(c*pow(X[i],k+2,P)*inv(k+2) for k,c in enumerate(F))
                       *inv(X[j]*H[j])) % P
    assert prod(W) % P != 0
    assert prod(z for row in J for z in row) % P == 149
    K = [[J[j][i]*W[j]*inv(W[i]) % P for j in I] for i in I]
    gamma = [-w*h % P for w,h in zip(W,H)]
    guards = [[inv(a*h) for a,h in zip(X,H)],
              [inv((1-a)*h) for a,h in zip(X,H)]]
    return (J,K), W, gamma, guards


def nullspace(rows, n):
    Z = [list(r) for r in rows]
    piv = []
    for j in range(n):
        i0 = len(piv)
        i = next((i for i in range(i0,len(Z)) if Z[i][j]), None)
        if i is None:
            continue
        Z[i], Z[i0] = Z[i0], Z[i]
        Z[i0] = [x*inv(Z[i0][j]) % P for x in Z[i0]]
        for k in range(len(Z)):
            if k == i0:
                continue
            a = Z[k][j]
            Z[k] = [(x-a*y) % P for x,y in zip(Z[k],Z[i0])]
        piv.append(j)
    basis = []
    for f in range(n):
        if f in piv:
            continue
        z = [0]*n
        z[f] = 1
        for i,j in enumerate(piv):
            z[j] = -Z[i][f] % P
        basis.append(z)
    return tuple(tuple(z) for z in Z[:len(piv)]), basis


def plain_cuts(J, fourth, fifth):
    r = [i for i in I if i != fifth]
    return [
      [J[i][fifth]*inv(diag_hull(I,i)) % P for i in I],
      [X[i]*J[i][fifth]*inv(diag_hull(I,i)) % P for i in I],
      [J[i][fourth]*inv(diag_hull(r,i)) % P if i in r else 0 for i in I]]


def latent_cuts(J, V, eta, order):
    out, reg = [], [i for i in I if i != eta]
    for k in I:
        prefix = [i for i in order[:k+1] if i != eta]
        suffix = order[k:]
        n = len(prefix)
        if n < 2:
            continue
        H = {i:inv(diag_hull(prefix,i)) for i in prefix}
        # Zero after advance ==> numerical values must fit a P_{g-3} head.
        def cut(source, g):
            for kk in range(n-(g-3)-1):
                out.append([sum(J[i][j]*t for j,t in source)*H[i]
                             *pow(X[i],kk,P) % P if i in prefix else 0
                             for i in reg])
        if n >= 4:
            for j in suffix:
                cut([(j,1)], 5)
        if n >= 3 and len(suffix) >= 2:
            a = suffix[-1]
            for j in suffix[:-1]:
                cut([(j,V[a]),(a,-V[j])], 4)
        if len(suffix) >= 3:
            a,b = suffix[-2:]
            for j in suffix[:-2]:
                cut([(j,(X[b]-X[a])*inv(V[j])),
                     (a,(X[j]-X[b])*inv(V[a])),
                     (b,(X[a]-X[j])*inv(V[b]))], 3)
    return out


def plain(banks, gamma):
    F, R = tuple([[plain_cuts(J,i,j) for i,j in permutations(I,2)] for J in banks])
    checks = 0
    for raw in F:
        rows, b = nullspace(raw,5)
        assert len(rows) == 3 and len(b) == 2
        ss = [trim(q) for q in zip(*b)]
        tt = [scale(pp(z for j,z in enumerate(ss) if j != i), gamma[i]) for i in I]
        for B in R:
            pols = [ps(scale(y,x) for x,y in zip(row,tt)) for row in B]
            g = ()
            for f in pols:
                g = gcd(g,f)
            assert g == (1,) and any(len(f) == 5 for f in pols)
            checks += 1
    assert checks == 400
    print("five plain pairs: 400 homogeneous reciprocal exclusions")


def latent(banks, gamma, guards):
    all_orders = tuple(permutations(I))
    checks, linear, ranks = 0, 0, []
    for eta in I:
        g = [gamma[i] for i in I if i != eta]
        rooms = []
        for J,V in zip(banks,guards):
            T = dict(nullspace(latent_cuts(J,V,eta,o),4) for o in all_orders)
            assert all(len(r) in (3,4) and len(b) <= 1 for r,b in T.items())
            rooms.append(T)
        F,R = rooms
        rank_ledger = tuple(tuple(sum(len(r) == i for r in T) for i in (3,4))
                            for T in rooms)
        ranks.append(rank_ledger)
        checks += len(F)*len(R)
        for r,b in F.items():
            if not b:             # four independent exact forward constraints
                continue
            v = b[0]
            t = [g[i]*prod(v[j] for j in range(4) if j != i) % P
                 for i in range(4)]
            for B in R:
                assert any(sum(x*y for x,y in zip(row,t)) % P for row in B)
                linear += 1
    assert ranks == [((22,1),(24,1)),((24,1),(24,1)),((24,1),(24,1)),
                     ((24,1),(24,1)),((24,1),(22,1))]
    assert checks == 3025 and linear == 2902
    print("one four-row latent fibre: 3025 reduced row-space pairs;",
          "2902 explicit reciprocal checks, no residue")


if __name__ == "__main__":
    banks, weights, gamma, guards = fixed_data()
    plain(banks,gamma)
    latent(banks,gamma,guards)

