"""Exact original tree recursions and two physical grade-seven contrasts."""
from construct2 import A,b,d,K,Z,O,old,kbox,multi,size,rank
from functools import lru_cache
from math import prod
@lru_cache(None)
def den(t):return size(t)*prod(den(u)for u in t)
@lru_cache(None)
def raw(t):
    cc=[raw(u)for u in t]
    return [prod((d(row,c[:len(row)])for c in cc),start=O)for row in A]
@lru_cache(None)
def normal(t):
    return [prod((size(u)*sum((x*normal(u)[i]for i,x in enumerate(row)),Z)for u in t),start=O)
            for row in A]
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def graft(n):
    T=[[],[()]]
    for k in range(2,n+1):T.append(sorted({v for t in T[-1]for v in grow(t)}))
    return T
fail=[]
for name,f,T in (("Root multiset",raw,multi(10)),("Leaf graft",normal,graft(10))):
    assert [len(v)for v in T[1:]]==[1,1,2,4,9,20,48,115,286,719]
    M=[]
    count=0
    for n,L in enumerate(T[1:10],1):
        for t in L:
            v=f(t)
            assert d(b,v)==O/(n if name=="Leaf graft"else den(t))
            pp=[v[17+i]-v[j]for i,j in enumerate(old)]
            if n<=6:assert not any(pp)
            if n==7:M.append(pp)
            count+=1
    assert count==486 and rank(M)==2
    for t in T[10]:
        z=d(b,f(t))-O/(10 if name=="Leaf graft"else den(t))
        if z:
            if name=="Leaf graft":z*=K(10)/den(t)
            fail.append((t,z))
            w=kbox(z)
            assert not w.contains(0)
            print(name+": all 486 exact, independent grade-seven mirror contrasts, first size-ten ordinary failure",t,w)
            break
assert len(fail)==2 and fail[0]==fail[1]
