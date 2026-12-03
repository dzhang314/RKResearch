"""Original dense-five and safe rooted source ranks, with two exact recursions."""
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


def rank(M):
    A = list(map(list, M))
    k = 0
    for j in range(len(A[0])):
        i = next((i for i in range(k, len(A)) if A[i][j]), None)
        if i is None:
            continue
        A[k], A[i] = A[i], A[k]
        a = A[k][j]
        A[k] = [x/a for x in A[k]]
        for i in range(k+1, len(A)):
            a = A[i][j]
            if a:
                A[i] = [x-a*y for x,y in zip(A[i], A[k], strict=True)]
        k += 1
        if k == len(A):
            break
    return k


def check(T, physical, label):
    assert list(map(len, T[1:])) == [1,1,2,4,9,20,48,115,286,719,1842]
    old = [physical(t) for n in range(1, 5) for t in T[n]]
    assert rank(old) == 6
    assert rank(old+[physical(t) for t in T[5]]) == 8
    for n in range(1, 6):
        for t in T[n]:
            scale = F(n,gamma(t)) if physical is norm else O
            p = [scale*dot(row,physical(t)) for row in D]
            assert p == [F(n,gamma(t))*(j==n-1) for j in range(len(D))]
    print(label + ": exact old ranks 6/8; all 17 original dense-five profiles")
    cols = tuple(zip(*D))
    for i,a in ((0,Z),(7,F(1,2)),(8,O)):
        assert [sum(c*a**j for j,c in enumerate(p)) for p in cols] == [F(i==j) for j in range(9)]
        assert [sum(c*a**(j+1)/F(j+1) for j,c in enumerate(p)) for p in cols] == list(A[i])+[Z]*(9-i)
    H = []
    for n,c,r in ((6,11,2),(7,19,4),(8,29,5),(9,47,6),(10,61,7),(11,91,8)):
        L = [t for t in T[n] if all(size(u)<=4 for u in t)]
        assert len(L) == c
        for t in L:
            scale = F(n,gamma(t)) if physical is norm else O
            h = [-scale*dot(row,physical(t)) for row in D]+[Z]*(11-len(D))
            h[n-1] += F(n,gamma(t))
            assert not any(h[n:])
            assert all(not sum(x*a**j for j,x in enumerate(h)) for a in (Z,F(1,2),O))
            H.append(h)
        assert rank(H) == r
        print(f"{label}: size {n} has {c} true safe roots, cumulative exact source rank {r}")
    print(label + ": exact original contact integration, evaluation and all safe vanishing")


if __name__ == "__main__":
    check(graft(11), phi, "leaf graft / original")
    check(multiset(11), norm, "root multiset / independently normalized")
