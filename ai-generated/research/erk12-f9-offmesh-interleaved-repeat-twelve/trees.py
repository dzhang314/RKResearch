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


def both(A,b):
    """Outward checks on the original literal rows; proof of equality is separate."""
    from flint import arb,fmpq
    A=[[x.v for x in row]for row in A]
    b=[x.v for x in b]
    Q=lambda d:arb(fmpq(1,d))
    ONE=arb(1)
    ZERO=arb(0)
    # First recursion constructs entire stage vectors from all true child vectors.
    @lru_cache(None)
    def vec(t):
        v=[ONE]*len(A)
        for child in t:
            w=vec(child)
            v=[u*sum((a*y for a,y in zip(R,w)),ZERO)for u,R in zip(v,A,strict=True)]
        return v
    # Second recursion is stage-local and recomputes using strict physical indexing.
    @lru_cache(None)
    def at(i,t):
        return prod(sum((A[i][j]*at(j,ch)for j in range(i)),ZERO)for ch in t)
    f=lambda t:sum((u*v for u,v in zip(vec(t),b,strict=True)),ZERO)
    g=lambda t:sum((u*at(i,t)for i,u in enumerate(b)),ZERO)
    def run(enum,h):
        counts=[]
        S=[]
        for n,l in enumerate(enum(12),1):
            counts.append(len(l))
            out=set()
            for t in l:
                err=h(t)-Q(den(t))
                assert 0 in err and abs(err)<Q(10**27),(n,name(t),err)
                out.add(t)
            S.append(frozenset(out))
        return counts,S
    a,t=run(graft_levels,f);c,u=run(part_levels,g)
    assert a==c==[1,1,2,4,9,20,48,115,286,719,1842,4766] and t==u
    print('Two independent outward literal rooted recursions each checked:',sum(a),'orders 1 through 12; every error bound < 1e-27')
    leaf=()
    for _ in range(12):leaf=(leaf,)
    u,v=f(leaf)-Q(den(leaf)),g(leaf)-Q(den(leaf))
    assert u.overlaps(v) and 0 not in u and 0 not in v
    assert arb(fmpq(607708,10**14))<u<arb(fmpq(607710,10**14))
    print('Explicit size-13 chaining tree:',name(leaf))
    print('True real order-13 chain defect:',u.str(22,radius=False))
    return u,v

if __name__=='__main__':
    from literal import actual
    from physical import physical
    A,b=physical(actual(verbose=False),check=False)
    both(A,b)
