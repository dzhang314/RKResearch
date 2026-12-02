"""Two literal, structurally different rooted recursions in the exact quadratic field."""
from functools import lru_cache
from math import prod
from fractions import Fraction
from quad import Q
from model import roster,mesh
from physical import physical
Z,O=Q(0),Q(1)
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def den(t):return size(t)*prod(map(den,t))
@lru_cache(None)
def name(t):return '['+''.join(map(name,t))+']'
@lru_cache(None)
def graft(t):
    return frozenset([tuple(sorted(t+((),)))]+[
        tuple(sorted(t[:i]+(q,)+t[i+1:]))for i,w in enumerate(t)for q in graft(w)])
def graft_levels(n):
    row={()}
    for j in range(n):
        yield sorted(row,key=name)
        row={s for t in row for s in graft(t)}
def part_levels(n):
    all0=[]
    def mux(k,r):
        if r==0:
            yield ()
        else:
            for j in range(k,len(all0)):
                t=all0[j];m=size(t)
                if m<=r:
                    for f in mux(j,r-m):
                        yield tuple(sorted((t,)+f))
    for m in range(1,n+1):
        row=sorted(set(mux(0,m-1)),key=name)
        yield row
        all0+=row
def checks(A,b,up=10):
    # First recurrence computes the full vector per tree.
    @lru_cache(None)
    def vec(t):
        v=[O]*len(A)
        for child in t:
            w=vec(child)
            v=[x*sum(a*y for a,y in zip(row,w)if a)for x,row in zip(v,A)]
        return v
    # The second recurrence is stage-local and independently sums by index.
    @lru_cache(None)
    def stage(t,i):
        return prod(sum(A[i][j]*stage(child,j)for j in range(i)if A[i][j]) for child in t)
    I1=[(name(t),sum(w*x for w,x in zip(b,vec(t))if w)-O/den(t))
        for v in graft_levels(up+1)for t in v]
    I2=[(name(t),sum(b[i]*stage(t,i)for i in range(len(b))if b[i])-O/den(t))
        for v in part_levels(up+1)for t in v]
    assert I1==I2
    length=sum(len(r)for r in graft_levels(up))
    assert length in (1205,3047)
    assert all(not a for _,a in I1[:length])
    p,r=next((p,r)for p,r in I1[length:]if r)
    print(f'Two independent exact tree enumerations: {length} rooted conditions through {up}; strict next failure at {p}')
    print('First failed elementary weight minus target (rational, radical):',r)
    return p,r
if __name__=='__main__':
    data=roster(mesh(Q(Fraction(1,15)),(1-Q(0,1))/2,(0,1,2,3),Q),Q)
    assert not data['gate']
    assert checks(*physical(data,Q))[1]
