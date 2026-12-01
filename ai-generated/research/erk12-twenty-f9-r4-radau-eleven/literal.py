"""Independent literal Butcher evaluation by canonical leaf graft."""
from functools import lru_cache
from math import prod
from flint import arb
from exact import check,rat
from build import choose,physical
@lru_cache(None)
def graft(t):
    L={tuple(sorted(t+((),)))}
    for i,q in enumerate(t):
        for s in graft(q):L.add(tuple(sorted(t[:i]+(s,)+t[i+1:])))
    return frozenset(L)
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
def name(t):return '['+''.join(map(name,t))+']'
def check_literal(A,b):
    z=arb(0);o=arb(1)
    @lru_cache(None)
    def flow(t):
        f=phi(t)
        return [sum((a*b for a,b in zip(row,f)),z)for row in A]
    @lru_cache(None)
    def phi(t):
        if not t:return [o]*len(b)
        return [prod(q)for q in zip(*map(flow,t))]
    ts=[()];counts=[];fails=[]
    for n in range(1,13):
        counts.append(len(ts))
        for j,t in enumerate(ts):
            d=fac(t)*sum((a*u for a,u in zip(b,phi(t),strict=True)),z)-o
            assert d.is_finite()
            if n<12:assert d.contains(0),(n,j,t,d)
            elif not d.contains(0):fails.append((j,name(t),d))
        if n<12:ts=sorted({t for q in ts for t in graft(q)})
    assert counts==[1,1,2,4,9,20,48,115,286,719,1842,4766]
    print('Independent literal leaf graft:',sum(counts[:-1]),'through eleven and',counts[-1],
        'size-twelve shapes;',len(fails),'strict failures.')
    assert len(fails)>=884
    j,t,d=fails[0]
    assert (j,t)==(189,'[[][][][[][[][][][][]]]]')
    assert rat('.00026433263877')<d<rat('.00026433263878')
    print('First strict size-twelve failure:',j,t,d.str(17))
    return fails
if __name__=='__main__':
    _,D=check(verbose=False)
    A,b=physical(D,choose(D,verbose=False),verbose=False)
    check_literal(A,b)
