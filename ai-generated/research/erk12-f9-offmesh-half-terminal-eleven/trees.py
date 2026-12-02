"""Independent leaf-graft and root-partition tree universes."""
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


def both(A,b,top=12):
    from collections import Counter
    Q=Fraction
    O=Q(1)
    # Computation one propagates one full stage vector for each tree.
    @lru_cache(None)
    def vec(t):
        v=[O]*len(A)
        for child in t:
            w=vec(child)
            v=[x*sum(a*y for a,y in zip(row,w))for x,row in zip(v,A,strict=True)]
        return v
    # Computation two recursively evaluates one physical stage at a time.
    @lru_cache(None)
    def at(i,t):
        return prod(sum(A[i][j]*at(j,child)for j in range(i))for child in t)
    w1=lambda t:sum(x*y for x,y in zip(b,vec(t),strict=True))
    w2=lambda t:sum(x*at(i,t)for i,x in enumerate(b))
    def check(levels,eval_):
        seen=[]
        bad={}
        for n,L in enumerate(levels(top),1):
            seen.append(len(L))
            for t in L:
                err=eval_(t)-Q(1,den(t))
                if n<=11:
                    assert not err,(n,name(t),err)
                elif err:
                    bad[name(t)]=err
        return seen,bad
    a,aerr=check(graft_levels,w1)
    d,derr=check(part_levels,w2)
    assert a==d==[1,1,2,4,9,20,48,115,286,719,1842,4766]
    assert aerr==derr and len(aerr)==2880
    leaf=()
    for i in range(11):leaf=(leaf,)
    err=aerr[name(leaf)]
    assert Q(2775,10**9)<err<Q(2776,10**9)
    # The whole output compares all 2,880 exact discrepancies,
    # not just the count or one diagnostic example.
    print('Two independent exact literal rooted recursions:',sum(a[:11]),'through 11 each;',len(aerr),'failures among',a[-1],'size-12 trees')
    print('First original order-12 failing tree:',name(leaf))
    print('Exact elementary weight minus target:',err)
    return aerr

if __name__=='__main__':
    import json
    from pathlib import Path
    from fixture import fixture
    from physical import physical
    A,b=physical(fixture())
    lit=json.loads(Path(__file__).with_name('tableau.json').read_text())
    assert A==[list(map(Fraction,row))for row in lit['A']]
    assert b==list(map(Fraction,lit['b']))
    both(A,b)
