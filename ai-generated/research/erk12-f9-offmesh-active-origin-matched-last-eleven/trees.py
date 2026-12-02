"""Two independent outward literal tree checks; exact equality comes from README proof."""
from arbnum import Ball as Q
from bound import fixture
from physical import physical
from fractions import Fraction
from math import prod
from itertools import combinations
from functools import lru_cache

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

def checks(A,b):
    O=Q(1)
    # First computation uses tree-indexed full stage vectors.
    @lru_cache(None)
    def vec(t):
        v=[O]*len(A)
        for child in t:
            w=vec(child)
            v=[x*sum(a*y for a,y in zip(row,w))for x,row in zip(v,A)]
        return v
    # Independent stage-by-stage entry recursion; do not drop interval zeros.
    @lru_cache(None)
    def stage(t,i):
        return prod(sum(A[i][j]*stage(child,j)for j in range(i)) for child in t)
    def allw(gen,rule):
        width=Q(Fraction(1,10**56))
        out=[]
        counts=[]
        for n,ts in enumerate(gen(12),1):
            count=0
            for t in ts:
                z=rule(t)-O/den(t)
                assert z.v.rad()<width.v,(n,name(t),z)
                if n<=11:assert not z,(n,name(t),z)
                elif z:out.append((name(t),z));count+=1
            counts.append(len(ts))
        assert sum(counts[:-1])==3047 and counts[-1]==4766
        return out
    one=allw(graft_levels,lambda t:sum(w*x for w,x in zip(b,vec(t))))
    two=allw(part_levels,lambda t:sum(b[i]*stage(t,i)for i in range(len(b))))
    assert len(one)==2880 and [n for n,z in one]==[n for n,z in two]
    assert all(a==b for (_,a),(_,b)in zip(one,two,strict=True))
    print(f'Two outward literal rooted checks: 3047 through 11 each; {len(one)} separate failures among the 4766 order-12 shapes')
    name0,defect=one[0]
    assert name0=="["*12+"]"*12
    assert Q(Fraction(-6431,10**11))<defect<Q(Fraction(-6430,10**11))
    print('First original order-12 failure:',name0)
    print('Elementary weight minus target:',defect.v.str(30,radius=True))
    return one

if __name__=='__main__':
    d=fixture()
    A,b=physical(d,Q,True,Fraction(1,250))
    checks(A,b)
