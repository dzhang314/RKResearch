#!/usr/bin/env python3
"""Fixed 15/60-role third- and fourth-passive veto with one free exterior knot."""
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path
from sys import argv

assert __debug__ and len(argv) == 2
provider = Path(argv[1]).resolve()
assert sha256(provider.read_bytes()).hexdigest() == (
    "96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d")
helpers = run_path(str(provider))["helpers"]
CASES = {
    1237: ([184, 435, 507, 731, 803, 1054], [18, 354, 409, 115], [745, 156, 400, 269]),
    100279: ([26138, 39768, 49844, 50436, 60512, 74142],
             [53536, 47773, 93180, 44462], [41789, 56169, 1429, 58498]),
    100931: ([19534, 20887, 49996, 50936, 80045, 81398],
             [89587, 69067, 74710, 28889], [87352, 60548, 15909, 95286]),
}

def check(p, S):
    inv, _, _, _, _, det, *_ = helpers(p, S)
    def trim(a):
        a = [x % p for x in a]
        while a and not a[-1]:
            a.pop()
        return a
    def total(xs):
        z = []
        for x in xs:
            z += [0] * max(0, len(x) - len(z))
            for i, a in enumerate(x):
                z[i] += a
        return trim(z)
    def scale(a, x):
        return trim([a*q for q in x])
    def sub(x, y):
        return total((x, scale(-1, y)))
    def mul(x, y):
        v = [0] * (len(x) + len(y) - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                v[i+j] += a*b
        return trim(v)
    def divide(x, y):
        x = trim(x)
        q = [0] * max(0, len(x) - len(y) + 1)
        a = inv(y[-1])
        while len(x) >= len(y):
            j = len(x) - len(y)
            q[j] = x[-1]*a % p
            x = sub(x, [0]*j + scale(q[j], y))
        return trim(q), x

    pre, post = [1]*4, [1]*4
    npre, npost = 0, 0
    for a, b in combinations(S, 2):
        F = trim([a*a*b*b*(a+b), a*b*(5*a*b-7*(a*a+b*b)),
                  (a+b)*(a*a+4*a*b+b*b), a*a-7*a*b+b*b])
        assert len(F) == 4
        lead = F[-1]
        F = scale(inv(lead), F)
        def red(q):
            return divide(q, F)[1]
        def times(x, y):
            return red(mul(x,y))
        def product(xs):
            q = [1]
            for x in xs:
                q = times(q, x)
            return q
        def recip(a):
            x, y, u, v = F, a, [], [1]
            while y:
                q, r = divide(x, y)
                x, y, u, v = y, r, v, sub(u, mul(q, v))
            assert len(x) == 1  # Unit in the whole monic cubic quotient.
            return red(scale(inv(x[0]), u))
        def norm(q):
            return det([(red([0]*j+q)+[0]*3)[:3] for j in range(3)])
        def evaluate(P, x):
            q = []
            for a0 in reversed(P):
                q = total((times(x,q), a0))
            return q
        def J(P, x):
            return times(x, evaluate([scale(inv(j+1), a0) for j,a0 in enumerate(P)], x))
        def hull(nodes):
            P = [[1]]
            for x in nodes:
                W = [[] for _ in range(len(P)+1)]
                for j, q in enumerate(P):
                    W[j] = sub(W[j],times(x,q))
                    W[j+1] = total((W[j+1],q))
                P = W
            return P
        def affine(a0, b0, x):
            w = scale(inv(a-b),sub(x,[b]))
            return total((times(w,a0), times(sub([1],w),b0)))

        tau = [0,1]
        all_clocks = [[], [1], *[[x] for x in S], tau]
        T = [[a],[b],tau]
        e1, e2 = [(a+b)%p,1], [a*b%p,(a+b)%p]
        R = [total((scale(6,times(x,x)), scale(-3,times(e1,x)), e2)) for x in T]
        gaps = [norm(sub(tau,x)) for x in all_clocks[:-1]]
        rho = [norm(q) for q in R]
        assert all(gaps) and all(rho)
        v = []
        for j,x in enumerate(T):
            d = product(sub(x,y) for i,y in enumerate(T) if i != j)
            v.append(product((x,x,x,d,d,recip(R[j]))))
        vinv = [recip(x) for x in v]
        row = [lead, prod(gaps)%p, prod(rho)%p, prod(map(norm,v))%p]
        assert all(row)
        pre = [a0*b0%p for a0,b0 in zip(pre,row)]
        npre += 1
        for c in (c for c in S if c not in (a,b)):
            R4 = [*T,[c]]
            K = hull([[],*R4])
            a0,b0 = [times(J(K,x),vinv[i]) for i,x in enumerate(T[:2])]
            roots = [norm(affine(a0,b0,x)) for x in all_clocks]
            assert all(roots), (p,a,b,c,roots)
            jcurrent = J(K,[c])
            vc = times(jcurrent,recip(affine(a0,b0,[c])))
            pieces = []
            for i,x in enumerate(R4):
                rest = [y for j,y in enumerate(R4) if j != i]
                weight = times([*v,vc][i],recip(product([x,*[sub(x,y) for y in rest]])))
                pieces.append([times(weight,q) for q in hull([[],*rest])])
            P = [total(xs) for xs in zip(*pieces)]
            j0,j1 = [times(J(P,x),vinv[i]) for i,x in enumerate(T[:2])]
            C = sub(J(P,[c]),times(vc,affine(j0,j1,[c])))
            assert not sub(J(K,tau),times(v[2],affine(a0,b0,tau)))
            assert not sub(J(P,tau),times(v[2],affine(j0,j1,tau)))
            row = [prod(roots)%p, norm(vc), norm(jcurrent), norm(C)]
            assert all(row), (p,a,b,c,row)
            post = [a0*b0%p for a0,b0 in zip(post,row)]
            npost += 1
    assert (npre,npost) == (15,60)
    return pre,post

for p,(S,pre,post) in CASES.items():
    assert check(p,S) == (pre,post)
    print("pinned one-exterior, actual rank-one three/four passive:", p, [15,60], pre, post)
