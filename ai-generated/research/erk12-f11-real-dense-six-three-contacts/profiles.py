"""Independent original rooted audits and literal eligible source rank proofs."""
from functools import lru_cache
from math import prod
from flint import arb, arb_mat
from model import birth,build,checkzero,dot,div,ev,prim

@lru_cache(None)
def size(t):return 1+sum(map(size,t))

@lru_cache(None)
def density(t):return size(t)*prod(map(density,t))

def leaves(t):
    yield tuple(sorted(((),)+t))
    for j,u in enumerate(t):
        for v in leaves(u):yield tuple(sorted(t[:j]+(v,)+t[j+1:]))

def graft(n):
    out=[None,((),)]
    for _ in range(2,n+1):out.append(tuple(sorted({s for t in out[-1] for s in leaves(t)})))
    return out

def multisets(n):
    def part(pool,k,j=0):
        if not k:yield ();return
        for i in range(j,len(pool)):
            if size(pool[i])>k:break
            for u in part(pool,k-size(pool[i]),i):yield (pool[i],)+u
    out=[None,((),)]
    for k in range(2,n+1):
        pool=[t for layer in out[1:] for t in layer]
        out.append(tuple(part(pool,k-1)))
    return out

def quotient(p,x,y):
    # Monic synthetic division by X(X-x)(X-y); the three zero remainders
    # are mathematical consequences of the checked physical contacts.
    checkzero(p[0]); q=list(p[1:])
    for z in (x,y):
        o=[arb(0)]*(len(q)-1)
        for i in reversed(range(len(o))):o[i]=q[i+1]+(z*o[i+1] if i+1<len(o) else arb(0))
        checkzero(q[0]+z*o[0]);q=o
    return q

def rank_lower(M):
    """Certify a lower bound from actual pivot interval nonzeros."""
    M=[list(r) for r in M]; k=0; cols=[]
    for j in range(len(M[0])):
        ids=[i for i in range(k,len(M)) if 0 not in M[i][j]]
        if not ids:continue
        i=max(ids,key=lambda i:abs(float(M[i][j].mid())))
        M[k],M[i]=M[i],M[k]
        for i in range(k+1,len(M)):
            q=div(M[i][j],M[k][j])
            for t in range(j+1,len(M[i])):M[i][t]-=q*M[k][t]
            M[i][j]=arb(0)
        cols.append(j);k+=1
        if k==len(M):break
    return k

def run(T,i,sign,kind):
    A,D,c=build(i,sign)
    pad=lambda r,n: r+[arb(0)]*(n-len(r))
    @lru_cache(None)
    def direct(t):
        fs=[direct(b) for b in t]
        return [prod((dot(r,v[:j]) for v in fs),start=arb(1)) for j,r in enumerate(A)]
    @lru_cache(None)
    def normalized(t):
        fs=[(size(b),normalized(b)) for b in t]
        return [prod((m*sum((u*v[k] for k,u in enumerate(r)),arb(0)) for m,v in fs),
                 start=arb(1)) for r in A]
    profile=direct if kind=="root multiset" else normalized
    def src(t):
        n=size(t); vals=profile(t)
        gt=arb(n)/density(t) if profile is direct else arb(1)
        out=pad([-dot(r,vals) for r in D],max(n,len(D)))
        out[n-1]+=gt
        return out
    assert [len(g) for g in T[1:]]==[1,1,2,4,9,20,48,115,286,719,1842]
    for L in T[1:7]:
        for t in L:
            for q in src(t):checkzero(q)
    assert rank_lower([profile(t) for L in T[1:7] for t in L])==11
    for L in T[1:8]:
        for t in L:
            gt=arb(size(t))/density(t) if profile is direct else arb(1)
            for j in (0,9,10):checkzero(profile(t)[j]-gt*c[j]**(size(t)-1))
    old=[t for L in T[7:9] for t in L]
    for t in old:
        s=src(t);r=src((t,))
        k=1 if profile is direct else size(t)
        for j in (0,9,10):checkzero(ev(r,c[j])-k*prim(s,c[j]))
    ranks=[]; eligible=[]; total=[]
    for n in range(7,12):
        words=[t for t in T[n] if all(size(u)<=6 for u in t)]
        eligible.append(len(words))
        total += [quotient(src(t),c[9],c[10]) for t in words]
        m=n-3
        r=rank_lower([pad(q,m) for q in total])
        assert r==m
        ranks.append(r)
    print("fibre",i,sign,kind,"dense 37 rank11, true contacts 85, unary",len(old),
          "eligible",eligible,"ranks",ranks)
if __name__=="__main__":
    for kind,gen in (("leaf graft",graft),("root multiset",multisets)):
        L=gen(11)
        for i in range(2):
            for sign in (-1,1):
                run(L,i,sign,kind)
