"""Exact safe spaces and two amplitude isolators, by separate root recursions."""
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


FIFTH = (
    (Z,Z,Z,F(10,27),F(-10,27),-O,O,Z,Z),
    (F(3,16),Z,F(-25,16),F(-275,96),F(-175,96),F(81,16),Z,O,Z),
)
SIXTH = tuple(map(F, ("-12","0","125","625/2","375/2","-4023/8","135/8","-128","1")))


def rref_solve(M, target):
    n = len(M[0])
    m = [list(r)+[a] for r,a in zip(M,target,strict=True)]
    pivots = []
    for j in range(n):
        i = len(pivots)
        k = next((k for k in range(i,len(m)) if m[k][j]), None)
        if k is None:
            continue
        m[i],m[k] = m[k],m[i]
        a = m[i][j]
        m[i] = [c/a for c in m[i]]
        for k in range(i+1,len(m)):
            a = m[k][j]
            if a:
                m[k] = [c-a*d for c,d in zip(m[k],m[i],strict=True)]
        pivots.append(j)
    assert all(not r[-1] for r in m[len(pivots):])
    out = [Z]*n
    for r,j in reversed(list(zip(m,pivots))):
        out[j] = r[-1]-dot(r,out)
    assert [dot(r,out) for r in M] == target
    return out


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
    def v(t):
        scale = F(size(t),gamma(t)) if physical is norm else O
        return [scale*x for x in physical(t)]

    assert all(not dot(q,v(t)) for q in FIFTH+(SIXTH,) for n in range(1,5) for t in T[n])
    assert all(not dot(SIXTH,v(t)) for t in T[5])
    assert rank([[dot(q,v(t)) for q in FIFTH] for t in T[5]]) == 2
    M = []
    for t in T[6]:
        w = v(t)
        h = [-dot(row,w) for row in D]+[F(6,gamma(t))]
        r = [dot(q,v(t[0])) for q in FIFTH] if len(t)==1 else [Z,Z]
        assert len(t)!=1 or size(t[0])==5
        s = dot(SIXTH,w)
        assert s == F(51,10)*h[1]+F(3,5)*h[2]-F(45,16)*r[0]-F(8,15)*r[1]
        M.append(h+r)
    assert rank([row[:-2] for row in M]) == 2
    assert rank(M) == 4
    for c in (0,1):
        y = [F(i==c+len(M[0])-2) for i in range(len(M[0]))]
        w = rref_solve(list(map(list,zip(*M))),y)
        assert sum(a*F(6,gamma(t)) for a,t in zip(w,T[6],strict=True))==0
        print(f"{label}: true size-six h=0, fifth amplitude {c+1} isolated on {sum(bool(x) for x in w)} roots")
    print(label + ": the independent old through-five annihilator is not a third size-six amplitude")


def linked(T,physical,label):
    ell=[Z]+list(map(F,("-81309/20900","-57221/52250","-6957/26125","-1174/26125")))
    f=[-F(45,16)*a-F(8,15)*b for a,b in zip(*FIFTH,strict=True)]
    rho=F(358,1045)

    def v(t):
        q=F(size(t),gamma(t)) if physical is norm else O
        return [q*x for x in physical(t)]

    def h(t):
        p=[-dot(row,v(t))for row in D]+[Z]*4
        p[size(t)-1]+=F(size(t),gamma(t))
        return p

    def I(f,x):
        return sum(c*x**(j+1)/F(j+1)for j,c in enumerate(f))

    L6=list(T[6])
    H6=[h(t)for t in L6]
    assert rank(H6)==2
    assert rank([[I(q,F(1,2)),I(q,O)]for q in H6])==2
    assert all(dot(g,ell)==F(51,10)*g[1]+F(3,5)*g[2] for g in H6)
    l6,h7=[],[]
    for n,r in ((6,O),(7,rho)):
        for t in T[n]:
            if any(size(u)>5 for u in t):
                continue
            w=next((u for u in t if size(u)==5),None)
            s=dot(f,v(w)) if w is not None else Z
            assert dot(SIXTH,v(t))==dot(ell,h(t))+r*s
            if n==7 and w is None:
                h7.append(h(t))
            if n==6 and w is None:
                l6.append(h(t))
    assert rank(h7)==3 and rank(l6+h7)==4
    assert sum(all(size(u)<=5 for u in t)for t in T[7])==28
    print(label+": original 20/28 linked size-six/seven reads, common ell on K P3, resonance 358/1045")
    print(label+": two original primitive means independent")

    L8=[t for t in T[8]if all(size(u)<=4 for u in t)]
    HH=[h(t)for t in L8]
    VV=[g+[dot(SIXTH,v(t))]for t,g in zip(L8,HH,strict=True)]
    assert len(L8)==29 and rank(HH)==3 and rank(VV)==4
    y=rref_solve(list(map(list,zip(*VV))),[Z]*9+[O])
    assert sum(a*F(8,gamma(t))for a,t in zip(y,L8,strict=True))==0
    print(label+": pure chi0 at actual safe size eight with h=0")

    MM=[]
    for t,g in zip(L6,H6,strict=True):
        ht=h((t,))
        hj=[Z]+[a/F(i+1)for i,a in enumerate(g)]
        k=[a-b for a,b in zip(ht,hj)]
        assert all(not sum(a*x**j for j,a in enumerate(k))for x in (Z,F(1,2),O))
        assert not any(k[6:])
        z=dot(SIXTH,v((t,)))-dot(f,v(t))-dot(ell,k)
        MM.append(g+[z])
    assert rank(MM)==3
    y=rref_solve(list(map(list,zip(*MM))),[Z]*9+[O])
    assert sum(a*F(6,gamma(t))for a,t in zip(y,L6,strict=True))==0
    print(label+": original unary size-seven mismatch isolated exactly with h6=0")


if __name__=="__main__":
    for T,ph,name in [(graft(11),phi,"leaf graft / original"),
                      (multiset(11),norm,"root multiset / independently normalized")]:
        check(T,ph,name)
        linked(T,ph,name)
