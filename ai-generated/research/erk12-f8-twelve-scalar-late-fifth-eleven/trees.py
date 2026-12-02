"""Two independent enumerators and evaluators of the same literal tableau."""
from physical import *
from functools import lru_cache

@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))

@lru_cache(None)
def density(t):
    return size(t)*prod(map(density,t))

@lru_cache(None)
def name(t):
    return '['+''.join(map(name,t))+']'

@lru_cache(None)
def graft(t):
    out={tuple(sorted(t+((),)))}
    for i,s in enumerate(t):
        out.update(tuple(sorted(t[:i]+(v,)+t[i+1:])) for v in graft(s))
    return frozenset(out)

def check(A,b,K):
    @lru_cache(None)
    def flow_vec(t):
        return [d0(r,weight_vec(t)) for r in A]
    @lru_cache(None)
    def weight_vec(t):
        return [prod(a) for a in zip(*(flow_vec(v) for v in t))] if t else [one]*20

    @lru_cache(None)
    def weight_entry(t,i):
        if not t:
            return one
        return prod(sum((x*weight_entry(v,j) for j,x in enumerate(A[i])
                         if not x.is_zero()),zero) for v in t)

    expected=[1,1,2,4,9,20,48,115,286,719,1842,4766]
    V=[()]
    N=0
    for n in range(1,13):
        assert len(V)==expected[n-1]
        if n==12:
            break
        for t in V:
            audit(d0(b,weight_vec(t))-one/density(t))
        N+=len(V)
        V=sorted({r for t in V for r in graft(t)})
    assert N==3047

    pool=[]
    for n in range(1,13):
        def children(start,free,t):
            if not free:
                yield t
                return
            for j in range(start,len(pool)):
                r=pool[j]
                k=size(r)
                if k>free:break
                yield from children(j,free-k,t+(r,))
        level={tuple(sorted(t)) for t in children(0,n-1,())}
        assert len(level)==expected[n-1]
        if n==12:
            assert set(V)==level
            break
        for t in level:
            audit(sum((w*weight_entry(t,i) for i,w in enumerate(b)
                       if not w.is_zero()),zero)-one/density(t))
        pool+=sorted(level)
    assert len(pool)==3047
    print('two independent exact-tableau outward audits: 3047 + 3047 rooted conditions through eleven')
    first=None
    good=0
    for t in V:
        v=d0(b,weight_vec(t))-one/density(t)
        w=sum((u*weight_entry(t,i) for i,u in enumerate(b) if not u.is_zero()),
              zero)-one/density(t)
        audit(v-w)
        assert (0 in w)==(0 in v)
        if 0 in v:
            assert abs(v)<aQ('1e-100') and abs(w)<aQ('1e-100')
            good+=1
        elif first is None:
            first=t,v
    assert first is not None
    print('both original size-twelve sweeps: 4766 each;',4766-good,'certified residuals separated from zero')
    t,v=first
    print('first order-twelve failure',name(t),v.str(24))

    # Fixed literal size-seven bush in all four-letter contexts.
    from itertools import product
    bush=((),)*6
    ctx=[]
    for w0 in product("LY",repeat=4):
        blocks=[0]
        for u in w0:
            if u=='Y':blocks[-1]+=1
            else:blocks.append(0)
        t=bush
        for k in reversed(blocks):
            t=tuple(sorted(((),)*k+(t,)))
        assert size(t)==12 and t in V
        ctx.append(t)
        audit(d0(b,weight_vec(t))-one/density(t))
        audit(sum((u*weight_entry(t,i) for i,u in enumerate(b)
                    if not u.is_zero()),zero)-one/density(t))
    assert len(set(ctx))==16
    print('all 16 genuine size-seven/four-letter order-twelve contexts pass the outward checks')

if __name__=='__main__':
    check(*tableau(with_data=True))
