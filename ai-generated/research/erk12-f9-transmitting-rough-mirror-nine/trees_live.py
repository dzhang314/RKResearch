"""Exact original conditions and literal effect of the actual compensated tap."""
from construct_live import A,Ab,b,d,K,O,Z,old_r,multi,size,kbox
from functools import lru_cache
from math import prod
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
def oracle(A,normal):
    @lru_cache(None)
    def f(t):
        if normal:
            z=[]
            for row in A:
                v=O
                for u in t:
                    v*=size(u)*sum((a*f(u)[i]for i,a in enumerate(row)),Z)
                z.append(v)
            return z
        xs=[f(u)for u in t]
        return [prod((d(row,x[:len(row)])for x in xs),start=O)for row in A]
    return f
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def graft(n):
    T=[[],[()]]
    for m in range(2,n+1):T.append(sorted({v for t in T[-1]for v in grow(t)}))
    return T
results=[]
for name,normal,T in (("Root multiset",False,multi(10)),("Leaf graft",True,graft(10))):
    f=oracle(A,normal); old=oracle(Ab,normal)
    sep=None; fail=None; count=0; live_r=False
    assert [len(x)for x in T[1:]]==[1,1,2,4,9,20,48,115,286,719]
    for n,L in enumerate(T[1:10],1):
        for t in L:
            y=f(t); p=d(b,y); assert p==O/(n if normal else density(t))
            v=old(t); assert y[:18]==v[:18]
            if n<=6:assert y[17]==y[old_r]
            if n==7 and y[17]!=y[old_r]:live_r=True
            if n<=7:assert y[-1]==v[-1]
            if n==8 and y[-1]!=v[-1]and sep is None:
                z=p-d(b,v)
                if normal:z*=K(n)/density(t)
                sep=t,z
            count+=1
    assert live_r and sep is not None and count==486
    for t in T[10]:
        q=d(b,f(t))-O/(10 if normal else density(t))
        if q:
            if normal:q*=K(10)/density(t)
            fail=t,q
            break
    assert fail and all(not kbox(q).contains(0)for q in (sep[1],fail[1]))
    results.append((sep,fail))
    print(name+": all 486 exact; blocking tap changes first size-eight output",sep[0],kbox(sep[1]))
    print(name+": first strict size-ten failure",fail[0],kbox(fail[1]))
assert results[0]==results[1]
