"""Two literal recursions; outward checks are not the equality proof."""
from functools import lru_cache
from math import prod
from construction import (build,arb,Z,O,dot,graft,multisets,size,density,checkzero,q)

def ph(A,normalize=False):
    @lru_cache(None)
    def f(t):
        v=[(size(u) if normalize else 1,f(u))for u in t]
        return [prod((n*dot(row,x)for n,x in v),start=O)for row in A]
    return f

def check(T,A,b,A0,norm,tag):
    v=ph(A,norm)
    old=ph(A0,norm)
    assert [len(L)for L in T[1:]]==[1,1,2,4,9,20,48,115,286,719,1842]
    changed=[]
    for n,L in enumerate(T[1:],start=1):
        err=[]
        for t in L:
            factor=arb(n)/density(t) if norm else O
            y=dot(b,v(t))*factor-O/density(t)
            if 0 not in y:err.append((t,y))
            else:checkzero(y)
            if n<=7:
                d=dot(b,[x-y for x,y in zip(v(t),old(t),strict=True)])*factor
                if 0 not in d:changed.append((n,t,d))
                else:checkzero(d)
        if n<=10:assert not err
        else:
            assert len(err)==1039
            t,d=err[0]
            assert t==((),(),(),((),(),(),(),(),()))
            assert q("-.000543974")<d<q("-.000543972")
    assert len(changed)>0 and all(n==7 for n,_,_ in changed)
    print(tag+": all 1205 residual intervals through ten, 1039 strict size-eleven failures")
    print(tag+": first failure in (-.000543974,-.000543972), genuine size-seven contact actuation")

if __name__=="__main__":
    A,b,_,_,_,_,_,A0=build()
    check(graft(11),A,b,A0,False,"leaf graft / original weights")
    check(multisets(11),A,b,A0,True,"root multiset / independent normalization")
