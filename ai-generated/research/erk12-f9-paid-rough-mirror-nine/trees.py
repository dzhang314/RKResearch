"""Two exact literal rooted recursions with mirror separation and next failure."""
from functools import lru_cache
from math import prod
from construct import A,b,O,Z,d,K,r,old_r,multi,size,kbox,I

@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
@lru_cache(None)
def original(t):
    xs=[original(u)for u in t]
    return [prod((d(row,x[:len(row)])for x in xs),start=O)for row in A]
@lru_cache(None)
def normalized(t):
    a=[]
    for row in A:
        z=O
        for u in t:
            v=Z
            for i,x in enumerate(row):v+=x*normalized(u)[i]
            z*=size(u)*v
        a.append(z)
    return a
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def graft(n):
    T=[[],[()]]
    for i in range(2,n+1):T.append(sorted({v for t in T[-1]for v in grow(t)}))
    return T

fail=[]
for name,f,T in (("Root multiset",original,multi(10)),
                 ("Leaf graft",normalized,graft(10))):
    assert [len(x)for x in T[1:]]==[1,1,2,4,9,20,48,115,286,719]
    count=0
    glimpse=None
    for n,ts in enumerate(T[1:10],1):
        for t in ts:
            v=f(t)
            expect=O/(n if name=="Leaf graft" else density(t))
            assert d(b,v)==expect,(name,t,n)
            if n<=6:assert v[old_r]==v[-1]
            if n==7 and v[old_r]!=v[-1] and glimpse is None:glimpse=t
            count+=1
    assert count==486 and glimpse is not None
    defect=None
    for t in T[10]:
        v=f(t)
        err=d(b,v)-(O/10 if name=="Leaf graft" else O/density(t))
        if err:
            if name=="Leaf graft":err*=K(10)/density(t)
            defect=t,err;break
    assert defect is not None
    fail.append(defect)
    w=kbox(defect[1])
    assert not w.contains(0)
    print(name+": all 486 exact; actual mirror first differs at size seven; first size-ten ordinary defect",defect[0],w)
assert fail[0]==fail[1]
