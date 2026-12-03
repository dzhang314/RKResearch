"""Two literal rooted recursions and the four actual centered square paths."""
from functools import lru_cache
from math import prod
from kernel9 import construct9,multi,size,I,psi,arb,kbox
A,b,c,B,q,gg=construct9()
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
    trees=tree_fn(10)
    assert [len(t)for t in trees[1:]]==[1,1,2,4,9,20,48,115,286,719]
    errors=[]
    for n in range(1,10):
        for t in trees[n]:
            b0=O/size(t) if mode=="Leaf graft" else O/density(t)
            z=weight(phi(t))-b0
            assert z.contains(0), (mode,n,t,z)
            errors.append(abs(z))
            if n<=5:
                g=O if mode=="Leaf graft" else O*n/density(t)
                assert all((j-g*x**(n-1)).contains(0)
                           for j,x in zip(phi(t)[9:],c[9:],strict=True))
    assert len(errors)==486 and max(errors)<I("1e-13")
    failures=[]
    for t in trees[10]:
        z=weight(phi(t))-(O/10 if mode=="Leaf graft" else O/density(t))
        if mode=="Leaf graft":z=z*size(t)/density(t)
        if not z.contains(0):failures.append((t,z))
    assert failures
    t,z=failures[0]
    assert t==((),(),(),((),(),(),(),()))
    assert I("-.0000013895")<z<I("-.0000013893")
    print(mode+": all 486 original conditions through 9 enclosed; "+str(len(failures))+
          " separated size-ten failures, displayed witness in (-.0000013895,-.0000013893)")
X=[kbox(z)for z in psi]+[Z]*10
s=av(X);sq=[a*a for a in s]
v1=[a*x for a,x in zip(sq,c,strict=True)]
v2=av(sq)
v3=[a*x for a,x in zip(s,av(s),strict=True)]
assert all((a-b).contains(0)for a,b in zip(s[9:],q,strict=True))
assert all(weight(v).contains(0)and abs(weight(v))<I("1e-13")for v in (sq,v1,v2,v3))
print("Four actual centered square replays: square, first mark, unary parent, nested square")
