"""Original root-multiset and independent leaf-graft audits in the actual sextic field."""
from functools import lru_cache
from math import prod
from build import A,D,C,ids,sig,mu,defect,mean,pad,dot,rank,hor,integ,K,Z,O
@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
@lru_cache(None)
def original(t):
    ch=[original(u)for u in t]
    return [prod((dot(row,v[:i])for v in ch),start=O)for i,row in enumerate(A)]
@lru_cache(None)
def normal(t):
    ch=[normal(u)for u in t]
    return [prod((sum(a*v[j]for j,a in enumerate(row))*size(u)
               for u,v in zip(t,ch,strict=True)),start=O)for row in A]
def grow(t):
    yield tuple(sorted(((),)+t))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def graft():
    T=[[],[()]]
    for n in range(2,8):T.append(sorted({v for t in T[-1]for v in grow(t)}))
    return T
def multi():
    def forest(nodes,n,j=0):
        if n==0:yield ()
        for k in range(j,len(nodes)):
            t=nodes[k]
            if size(t)>n:break
            for L in forest(nodes,n-size(t),k):yield (t,)+L
    T=[[],[()]]
    for n in range(2,8):
        T.append(list(forest([t for L in T for t in L],n-1)))
    return T
def src(t,mode):
    b=(normal if mode else original)(t)
    n=size(t);out=pad([-dot(row,b)for row in D],max(n,5))
    out[n-1]+=O if mode else K(n)/density(t)
    return out
for mode,T in [(False,multi()),(True,graft())]:
    assert [len(x)for x in T[1:]]==[1,1,2,4,9,20,48]
    ph=normal if mode else original
    assert rank([ph(t)for L in T[1:6]for t in L])==8
    assert rank([ph(t)for L in T[1:7]for t in L])==9
    assert all(not any(src(t,mode))for L in T[1:6]for t in L)
    H=[src(t,mode)for t in T[6]]
    assert rank(H)==rank(H+[defect,pad(mean,6)])==2
    safe=[src(t,mode)for t in T[7]if all(size(u)<=5 for u in t)]
    assert len(safe)==28 and rank([pad(x,7)for x in H+safe])==4
    for d in H:
        J=integ(d)
        assert hor(J,sig)==mu*hor(J,O)
    assert any(hor(integ(d),O)for d in H)
    assert all(hor(integ(defect),C[j])==0 for j in ids)
    for n in range(8,12):
        safe.append(src(((),)*(n-1),mode))
        assert rank([pad(x,n)for x in H+safe])==n-3
    assert all(not hor(x,C[j])for x in H+safe for j in ids)
    for t in T[6]:
        f=src(t,mode); u=src((t,),mode)
        for j in ids:
            assert hor(u,C[j])==(size(t) if mode else 1)*hor(integ(f),C[j])
    kind="Leaf graft" if mode else "Root multiset"
    print(kind+": true dense-five 17, profile ranks 8/9, H6 rank2 with exactly one primitive mean; eligible ranks 4..8")
