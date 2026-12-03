"""Two literal rooted recursions and the four actual centered square paths."""
from functools import lru_cache
from math import prod
from literal import A,b,C as c,q,arb,I,psi,kk,size,multi
Z=arb(0);O=arb(1)
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
def av(v):
    return [sum((a*x for a,x in zip(row,v)),Z)for row in A]
def weight(v):
    return sum((a*x for a,x in zip(b,v,strict=True)),Z)
@lru_cache(None)
def original(t):
    return [prod(u,start=O)for u in zip(*(av(original(s))for s in t),strict=True)] if t else [O]*19
@lru_cache(None)
def normalized(t):
    return [prod((size(s)*sum((a*normalized(s)[j]for j,a in enumerate(row)),Z)for s in t),start=O)for row in A]
def growth(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for z in growth(u):yield tuple(sorted(t[:i]+(z,)+t[i+1:]))
def graft(n):
    T=[[],[()]]
    for j in range(2,n+1):T.append(sorted({v for u in T[-1]for v in growth(u)}))
    return T
for mode,tree_fn,phi in (("Root multiset",multi,original),("Leaf graft",graft,normalized)):
    trees=tree_fn(11)
    assert [len(t)for t in trees[1:]]==[1,1,2,4,9,20,48,115,286,719,1842]
    errors=[]
    for n in range(1,11):
        for t in trees[n]:
            b0=O/size(t) if mode=="Leaf graft" else O/density(t)
            z=weight(phi(t))-b0
            assert z.contains(0), (mode,n,t,z)
            errors.append(abs(z))
            if n<=5:
                g=O if mode=="Leaf graft" else O*n/density(t)
                assert all((j-g*x**(n-1)).contains(0)
                           for j,x in zip(phi(t)[9:],c[9:],strict=True))
    assert len(errors)==1205 and max(errors)<I("1e-13")
    failures=[]
    for t in trees[11]:
        z=weight(phi(t))-(O/11 if mode=="Leaf graft" else O/density(t))
        if mode=="Leaf graft":z=z*size(t)/density(t)
        if not z.contains(0):failures.append((t,z))
    assert failures
    print(mode+": all 1205 original conditions through 10 enclosed",len(failures),"size-eleven separated failures; first",failures[0])
X=[kk(z.pack())for z in psi]+[Z]*10
s=av(X);sq=[a*a for a in s]
v1=[a*x for a,x in zip(sq,c,strict=True)]
v2=av(sq)
v3=[a*x for a,x in zip(s,av(s),strict=True)]
assert all((a-b).contains(0)for a,b in zip(s[9:],q,strict=True))
assert all(weight(v).contains(0)and abs(weight(v))<I("1e-13")for v in (sq,v1,v2,v3))
print("Four actual centered square replays: square, first mark, unary parent, nested square")
