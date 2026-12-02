"""Two genuine tableau recursions; valid exact endpoint is proved algebraically."""
from point_two_old_physical import *
from functools import lru_cache
from math import prod
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def density(t):return size(t)*prod(map(density,t))
@lru_cache(None)
def name(t):return '['+''.join(map(name,t))+']'
@lru_cache(None)
def graft(t):
    return frozenset([tuple(sorted(t+((),)))]+[
        tuple(sorted(t[:i]+(q,)+t[i+1:]))for i,w in enumerate(t)for q in graft(w)])
def gather(n):
    T={()}
    for k in range(1,n+1):
        yield T
        T={s for t in T for s in graft(t)}
def parts(n):
    pool=[]
    for k in range(1,n+1):
        def recurse(i,n,pre):
            if n==0:yield pre
            else:
                for j in range(i,len(pool)):
                    r=pool[j]; s=size(r)
                    if s>n:break
                    yield from recurse(j,n-s,pre+(r,))
        nexts={tuple(sorted(t))for t in recurse(0,k-1,())}
        yield nexts
        pool+=sorted(nexts)
def audit(A,b):
    @lru_cache(None)
    def P(t):
        v=[o]*20
        for q in t:
            w=P(q)
            v=[a*dot(r,w,z)for a,r in zip(v,A)]
        return v
    @lru_cache(None)
    def W(t,i):
        return prod((sum((a*W(q,j)for j,a in enumerate(A[i])if not a.is_zero()),z)for q in t),start=o)
    m=0; fails=[]
    for n,(T,T2) in enumerate(zip(gather(11),parts(11)),1):
        assert T==T2
        for t in sorted(T):
            f=dot(b,P(t),z)-o/density(t)
            g=sum((w*W(t,i)for i,w in enumerate(b)if not w.is_zero()),z)-o/density(t)
            eq(f-g)
            if n<11:eq(f);eq(g);m+=1
            else:
                assert (0 in f)==(0 in g)
                if 0 not in f:fails.append((t,f))
    assert m==1205 and fails
    t,v=fails[0]
    print('Independent literal outward order checks: 1205+1205 through ten')
    print('Both original size-eleven recursions:',len(T),'trees;',len(fails),'separated failures')
    print('First actual order-eleven failure',name(t),v.str(22))
if __name__=='__main__':audit(*physical())
