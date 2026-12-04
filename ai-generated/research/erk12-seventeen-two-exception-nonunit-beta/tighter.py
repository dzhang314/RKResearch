"""Contraction refinement of the authenticated seed enclosure, without changing its root."""
def clip(v):
    import certify as c
    from finish import build
    raw=c.run()
    raw0=raw[:]
    U=c.U;I=c.I
    M=[[I(x)for x in rr]for rr in c.T['inverse']]
    # c.run verifies the 2^-70 Lipschitz bound for c-M*F(c) on raw0.
    for _ in range(7):
        center=[I((a.lo+a.hi)//2)for a in raw]
        R=max(max(q.lo-p.lo,p.hi-q.hi)for q,p in zip(center,raw))
        G=[z-c.dot(rr,c.circuit(center,c.Q)[0])for z,rr in zip(center,M)]
        shift=(R+(1<<70)-1)//(1<<70)+1
        raw=[I(a.lo-shift,a.hi+shift)for a in G]
        assert all(b.lo>=a.lo and b.hi<=a.hi for a,b in zip(raw0,raw))
    assert max(a.hi-a.lo for a in raw)<U//10**215
    A,b,P,aux=build(raw,c.Q)
    S,G,M,s,t,a,d=aux
    return [[v.emb(w)for w in r]for r in A],list(map(v.emb,b)),v.arb_poly(list(map(v.emb,G))),v.emb(s),[[v.emb(w)for w in r[2]]for r in P]
