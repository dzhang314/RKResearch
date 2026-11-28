#!/usr/bin/env python3
"""Exact center h=1 in the quadratic, full-rank rear-star affine case."""
from rear_star_pure_rank import *
def at_h(P):
    R={}
    for (i,j,k),v in P.to_dict().items():R[k,j]=R.get((k,j),0)+v
    return C2.from_dict({ix:z for ix,z in R.items() if z})
if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(so) if so.exists() else None
    Delta,adj,*_=centered()
    eq,true,F=setup('S',True,False,True);x,y,z=C.gens()
    GS=true+(Delta.n,pure(Delta,adj)[2].n,F,z-1,z-2)
    guard=list(map(at_h,GS));assert all(guard)
    r=[(k,strip(Q,guard)) for k,P in eq if (Q:=at_h(P))]
    for k,P in r:print(' h=1 row',k,deg(P),flush=True)
    pick=dict(r)
    A=projection([pick[k] for k in ('P','G','01','02','X','Z') if k in pick],
             [g for g in guard if deg(g)[1]==0],backend,limit=12)
    print(' h=1 exact u factors',[(f.degree(),j) for f,j in A.factor()[1]],flush=True)
    for f,j in A.factor()[1]:
        c0=certificate(f,[P for _,P in r],guard)
        print(' h=1 exact u factor',f.degree(),j,c0,flush=True)
        assert c0[0] in proved
