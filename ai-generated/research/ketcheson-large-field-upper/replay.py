"""Reproduce Ketcheson pipeline over small prime fields; independent tree enumeration."""
import math
import sys
import numpy as np
from sympy import nextprime
sys.path.insert(0,sys.argv[1])
import build as F

def trees(p):
    by=[[],[()]]
    for n in range(2,p+1):
        pool=[(t,k) for k in range(1,n) for t in by[k]]
        def forests(k,pos):
            if not k:
                yield ()
            else:
                for i in range(pos,len(pool)):
                    t,w=pool[i]
                    if w>k: break
                    for tail in forests(k-w,i):
                        yield (t,)+tail
        by.append(list(forests(n-1,0)))
    return by

def verify(A,b,p,ell,by):
    # Exact integer arithmetic (the small primes here fit into int64).
    A=np.asarray(A,dtype=np.int64)
    b=np.asarray(b,dtype=np.int64)
    assert np.all(np.triu(A)==0)
    integrated={}
    count=0
    for k in range(1,p+1):
        for t in by[k]:
            v=np.ones(len(b),dtype=np.int64)
            fac=k
            for u in t:
                v=v*integrated[u][0]%ell
                fac=fac*integrated[u][1]%ell
            assert (int(b@v)*fac)%ell==1, (k,t)
            integrated[t]=(A@v%ell,fac)
            count+=1
    return count

print("order prime stages successes trees_per_tableau attempts")
for p in range(3,14):
    n=(p-1)//2
    N=3*p+math.isqrt(4*p**3)//3
    ell=int(nextprime(max(n*(n+1)//2+1,2*N+n+1)))
    F.P=ell
    by=trees(p)
    counts=[len(ts) for ts in by[1:]]
    assert counts==[1,1,2,4,9,20,48,115,286,719,1842,4766,12486][:p]
    checked=[]
    attempts=0
    for seed in range(4):
        for retry in range(20):
            attempts+=1
            try:
                A,c,b,n,e=F.method(p,seed=1000*seed+p+100000*retry,mode="trigen")
                break
            except (AssertionError,ValueError,RuntimeError):
                if retry==19: raise
        assert np.array_equal(np.asarray(A).sum(axis=1)%ell,c)
        assert len(b)==F.acount(p,"trigen")
        assert len(b)<=3*p+math.isqrt(4*p**3)//3
        checked.append(verify(A,b,p,ell,by))
    print(f"{p} {ell} {len(b)} {len(checked)} {checked[0]} {attempts}",flush=True)
