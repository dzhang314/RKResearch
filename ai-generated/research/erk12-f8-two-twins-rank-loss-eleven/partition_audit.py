"""Independent multiset partition rooted census on the already literal 20 rows."""
from itertools import combinations_with_replacement
from functools import lru_cache
from math import prod
from flint import arb
from deficient_tableau import A,b,o,z

@lru_cache(None)
def parts(m,k=1):
    if m==0:
        return [()]
    return [(j,*rest)for j in range(k,m+1)for rest in parts(m-j,j)]
def groups(parts,j=0,below=()):
    if j==len(parts):
        yield below
        return
    k=parts[j]
    e=j
    while e<len(parts) and parts[e]==k:
        e+=1
    for B in combinations_with_replacement(T[k],e-j):
        yield from groups(parts,e,below+B)
def name(a):
    return '['+''.join(map(name,a))+']'
T={1:[()]}
for j in range(2,13):
    T[j]=[B for cp in parts(j-1)for B in groups(cp)]
    assert len(T[j])==len(set(T[j]))
assert [len(T[j])for j in range(1,13)]==[1,1,2,4,9,20,48,115,286,719,1842,4766]

@lru_cache(None)
def degree(q):
    return 1+sum(map(degree,q))
@lru_cache(None)
def tf(q):
    return degree(q)*prod(map(tf,q))
@lru_cache(None)
def elem(q):
    if not q:
        return [o]*20
    return [prod(col)for col in zip(*(ago(x)for x in q))]
@lru_cache(None)
def ago(q):
    e=elem(q)
    return [sum((c*e[i]for i,c in enumerate(row)),z) for row in A]
def residual(t):
    return tf(t)*sum((w*e for w,e in zip(b,elem(t))),z)-o
for j in range(1,12):
    for t in T[j]:
        v=residual(t)
        assert 0 in v and abs(v)<arb("1e-45")
next_e=[(name(t),residual(t))for t in T[12]if 0 not in residual(t)]
assert len(next_e)==1900
w=next(e for n,e in next_e if n=="[[][][][][][[][][][][]]]")
assert w>arb("+.0002874048464028") and w<arb("+.0002874048464030")
print("independent multiset 3047 original conditions through eleven; 1900/4766 size-twelve separated")
print("literal [[][][][][][[][][][][]]] normalized defect in (+.0002874048464028,+.0002874048464030)")
