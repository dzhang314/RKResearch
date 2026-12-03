"""Two exact original-rooted catalogues; recover the source isolators."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import prod
from pathlib import Path
import json
import os

HERE = Path(__file__).resolve().parent
R = Path(os.environ.get("RK_RESEARCH_DIR", HERE.parent))
raw = (R / "erk12-f9-two-independent-sixth-means" / "literal.json").read_bytes()
assert sha256(raw).hexdigest() == "92b72bfeb31eb31a0376d543f5d0a65702dc560723d823b5481a62f542f43ab7"
head = json.loads(raw)
A = tuple(tuple(map(F, r)) for r in head["A"])
D = tuple(tuple(map(F, r)) for r in head["D"])
assert [len(r) for r in A] == list(range(9))
Z, O = F(0), F(1)


@lru_cache(None)
def size(t):
    return 1 + sum(map(size, t))


@lru_cache(None)
def gamma(t):
    return size(t) * prod(map(gamma, t))


def grafts(t):
    yield tuple(sorted(((),) + t))
    for i, u in enumerate(t):
        for v in grafts(u):
            yield tuple(sorted(t[:i] + (v,) + t[i + 1:]))


def graft(n):
    out = [(), ((),)]
    for _ in range(2, n + 1):
        out.append(tuple(sorted({s for t in out[-1] for s in grafts(t)})))
    return out


def multiset(n):
    out = [(), ((),)]

    def forests(pool, k, i=0):
        if not k:
            yield ()
        for j in range(i, len(pool)):
            s = size(pool[j])
            if s > k:
                break
            for u in forests(pool, k - s, j):
                yield (pool[j],) + u

    for k in range(2, n + 1):
        pool = [t for layer in out[1:] for t in layer]
        out.append(tuple(sorted(tuple(sorted(t)) for t in forests(pool, k - 1))))
    return out


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), Z)


@lru_cache(None)
def phi(t):
    child = list(map(phi, t))
    return [prod((dot(r, u) for u in child), start=O) for r in A]


@lru_cache(None)
def norm(t):
    child = [(size(u), norm(u)) for u in t]
    return [prod((n * dot(r, u) for n, u in child), start=O) for r in A]


def coeff(P, left, right, centre):
    x = [O, Z, Z, Z]
    for v in P:
        y = dot(left, v)
        a = dot(right, v) - y
        b = y + centre * a
        x = [b*x[0], b*x[1]+a*x[0], b*x[2]+a*x[1], b*x[3]+a*x[2]]
    return x


def echelon(M, target=None):
    n = len(M[0])
    m = [list(r) + ([] if target is None else [y]) for r, y in
         zip(M, [None]*len(M) if target is None else target, strict=True)]
    pivots = []
    for j in range(n):
        i = len(pivots)
        k = next((k for k in range(i, len(m)) if m[k][j]), None)
        if k is None:
            continue
        m[i], m[k] = m[k], m[i]
        x = m[i][j]
        m[i] = [v/x for v in m[i]]
        for k in range(i + 1, len(m)):
            x = m[k][j]
            if x:
                m[k] = [v-x*w for v, w in zip(m[k], m[i], strict=True)]
        pivots.append(j)
        if len(pivots) == len(m):
            break
    if target is None:
        return len(pivots)
    x = [Z]*n
    assert all(not r[-1] for r in m[len(pivots):])
    for r, j in reversed(list(zip(m, pivots))):
        x[j] = r[-1] - dot(r, x)
    assert [dot(r, x) for r in M] == target
    return x


def check(T, physical, tag):
    assert list(map(len, T[1:])) == [1,1,2,4,9,20,48,115,286,719]
    for L in T[1:6]:
        for t in L:
            v = physical(t)
            if physical is norm:
                v = [F(size(t), gamma(t))*x for x in v]
            original = [dot(row, v) for row in D]
            assert original == [F(size(t), gamma(t))*(j == size(t)-1)
                                for j in range(len(D))]
    assert [sum(r) for r in A][8] == 1
    assert [sum(D[k][j]/F(k+1) for k in range(len(D))) for j in range(9)] == list(A[8]) + [Z]
    for i, j, q in ((3,4,F(1,3)), (5,6,F(-5,24))):
        left, right = A[i], A[j]
        assert sum(left) == sum(right) and left+(Z,)*(j-i) != right
        assert all(dot(left, phi(t)) == dot(right, phi(t)) for L in T[1:3] for t in L)
        assert any(dot(left, phi(t)) != dot(right, phi(t)) for t in T[3])
        for n, count, ranks, k in ((7,28,(7,7,7),None),
                                    (8,47,(7,8,8),9),
                                    (10,142,(7,8,9),10)):
            L = [t for t in T[n] if all(size(u) <= 5 for u in t)]
            assert len(L) == count
            M = []
            for t in L:
                v = physical(t)
                if physical is norm:
                    allchild = [[size(u)*x for x in physical(u)] for u in t]
                    scale = F(size(t), gamma(t))
                else:
                    allchild = [physical(u) for u in t]
                    scale = O
                p = coeff(allchild, left, right, q)
                assert scale*p[0] == scale*prod(
                    dot(left, u)+q*(dot(right, u)-dot(left, u)) for u in allchild)
                degree = 3 if n == 10 else 2
                for theta, row in ((Z,i), (O,j)):
                    assert sum(p[l]*(theta-q)**l for l in range(degree+1)) == v[row]
                Q = lambda theta: sum(p[l]*(theta-q)**l for l in range(degree+1))
                assert (Q(-O)-2*Q(Z)+Q(O))/2 == p[2]-3*q*p[3]
                M.append([scale*x for x in v+p[2:]])
            actual = tuple(echelon([r[:j] for r in M]) for j in (9,10,11))
            assert actual == ranks
            if k is not None:
                y = [F(i == k) for i in range(11)]
                x = echelon(list(map(list, zip(*M))), y)
                assert sum(xi*F(n,gamma(t)) for xi,t in zip(x,L,strict=True)) == 0
                print(f"{tag}, pair {i+1}/{j+1}, size {n}: {count} true eligible; "
                      f"ranks {actual}; pure {'quadratic' if k == 9 else 'cubic'} "
                      f"isolator on {sum(bool(a) for a in x)} trees")
            else:
                print(f"{tag}, pair {i+1}/{j+1}, size {n}: {count} true eligible; ranks {actual}")
    print(tag + ": strict old origins, original dense-five and horizon primitive checked")


if __name__ == "__main__":
    check(graft(10), phi, "leaf graft / original")
    check(multiset(10), norm, "root multiset / independently normalized")
