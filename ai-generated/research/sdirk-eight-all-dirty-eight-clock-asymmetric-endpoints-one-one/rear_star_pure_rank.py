#!/usr/bin/env python3
"""Rank-safe residual equation in the rear-star squared offset s."""
from rear_star_rankloss import *
from check_rear_star_rank import finalize

def pure(Delta,adj):
    (a,b),(c,d0),(e,f)=adj
    return [Delta*e-a*c,Delta*(f-e/2)-a*d0-b*c,-Delta*f/2-b*d0]

def identity_poly(Delta,adj,E,gu,D,backend):
    P=pure(Delta,adj)
    guards=gu+[D]
    gh=[g for g in guards if not deg(g)[1]]
    rows=[strip(toHU(t.n),guards) for t in P]
    assert all(strip(toHU(t.d),guards).is_constant() for t in P)
    for i in (0,1):
        eq=adj[i][0]+2*adj[i][1]
        assert strip(toHU(eq.d),guards).is_constant()
        B=strip(toHU(eq.n),guards)
        pro=[B,*rows]
        H=None
        for j,R in enumerate(rows):
            if deg(B.gcd(R))[1]>0:continue
            Q0=res(B,R,backend)
            if not Q0:continue
            h0=hd(strip(Q0,gh));H=h0 if H is None else H.gcd(h0)
            print('identity poly projection',i,j,deg(B),h0.degree(),H.degree(),flush=True)
            if H.degree()<=15:break
        assert H is not None
        finalize(H,pro,guards,E,'pure identity '+str(i))

if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(so) if so.exists() else None
    Delta,adj,E,gu,D,A0,A1,gh=prepare()
    identity_poly(Delta,adj,E,gu,D,backend)
