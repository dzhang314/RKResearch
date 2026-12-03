"""Independent original and normalized exact rooted census of the literal rebuild."""
from functools import lru_cache
from math import prod
from hashlib import sha256
from model import (here,K,Z,O,assemble,verify_coeffs,within)

@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))

@lru_cache(None)
def gamma(t):
    return size(t)*prod(map(gamma,t))

def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),Z)

def graft_at(t):
    yield tuple(sorted(((),)+t))
    for j,u in enumerate(t):
        for w in graft_at(u):
            yield tuple(sorted(t[:j]+(w,)+t[j+1:]))

def graft(n):
    T=[(),((),)]
    for _ in range(2,n+1):
        T.append(tuple(sorted({u for t in T[-1]for u in graft_at(t)})))
    return T

def multi(n):
    T=[(),((),)]
    def part(P,l,j=0):
        if not l:
            yield ()
        for i in range(j,len(P)):
            n=size(P[i])
            if n>l:break
            for u in part(P,l-n,i):
                yield (P[i],)+u
    for k in range(2,n+1):
        P=[v for L in T[1:] for v in L]
        T.append(tuple(sorted(tuple(sorted(t))for t in part(P,k-1))))
    return T

def orig(A):
    @lru_cache(None)
    def rec(t):
        child=list(map(rec,t))
        return [prod((dot(r,v)for v in child),start=O)for r in A]
    return rec

def norm(A):
    @lru_cache(None)
    def rec(t):
        child=[(size(u),rec(u))for u in t]
        return [prod((n*sum(a*b for a,b in zip(r,v))for n,v in child),start=O)for r in A]
    return rec

def check(A,b,plain,T,E,weight,name):
    F,G=E(A),E(plain)
    assert [len(v)for v in T[1:]]==[1,1,2,4,9,20,48,115,286,719]
    for n,L in enumerate(T[1:],start=1):
        bad=[];changed=[]
        for t in L:
            y=dot(b,F(t))*weight(t)
            z=dot(b,G(t))*weight(t)
            if y!=O/gamma(t):bad.append((t,y-O/gamma(t)))
            if y!=z:changed.append((t,y-z))
        if n<10:assert not bad and not changed
        else:
            assert len(bad)==494 and len(changed)==260
            t=((),(),(),((),(),(),(),()))
            assert bad[0][0]==t==changed[0][0]
            assert within(bad[0][1],".0000051586",".0000051588")
            assert within(changed[0][1],"-.0000007803","-.0000007801")
    print(name+": 486 exact through nine; 494 distinct size-ten failures")
    print(name+": first size-ten defect in (.0000051586,.0000051588)")
    print(name+": 260 true changes at size ten; first in (-.0000007803,-.0000007801)")

if __name__=="__main__":
    data,A,b,B,ba=verify_coeffs()
    assert sha256(data).hexdigest()==(here/"literal.sha256").read_text().strip()
    plain,b0=assemble(B,ba,False)
    assert b==b0 and [sum(r)for r in A]==[sum(r)for r in plain]
    check(A,b,plain,graft(10),orig,lambda t:O,"leaf graft / literal")
    check(A,b,plain,multi(10),norm,lambda t:K(size(t))/gamma(t),"root multiset / normalized")
