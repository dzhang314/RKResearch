#!/usr/bin/env python3
"""Exact low-factor exclusion in the centered rear-star true quadratic chart."""
from rear_star_pure_rank import *
from bivariate_crt import result
from finite_nested_place import no_d_place
from check_split_T_rear import check
from itertools import product

def dproject(A,B,bi):
    if bi is None:
        W=A.resultant(B,'d').to_dict()
        assert not any(j for i,j,k in W)
        return C2.from_dict({(i,k):v for (i,j,k),v in W.items()})
    def swap(P):
        return P.context().from_dict({(i,k,j):v for (i,j,k),v in P.to_dict().items()})
    return C2.from_dict(result(swap(A),swap(B),bi).to_dict())

def cover(H,P,gu,E,tag):
    for f,k in H.factor()[1]:
        x=check(f,P,E)
        if not x:x=no_d_place(f,P,E,limit=240)
        if not x:
            q=certificate(f,P,gu)
            if q[0] in proved:x=q
        print('low chart',tag,'h degree',f.degree(),'mult',k,x,flush=True)
        assert x is not None
if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    so2=Path(environ.get('RK_BIMP_LIB','/tmp/astra-sdirk8-bicrt.so'))
    backend=fast_kernel(so) if so.exists() else None
    bi=so2 if so2.exists() else None
    Delta,adj,E,gu,D,*_=prepare();rows=dict(E);p=rows['P']
    coeff=pure(Delta,adj);H,U=C2.gens()
    guards=gu+[D,toHU(coeff[2].n),U-1,U-2]
    gh=[g for g in guards if not deg(g)[1]]
    A=strip(dproject(p,rows['X'],bi),guards);B=strip(dproject(p,rows['Z'],bi),guards)
    Fa=A.factor()[1];Fb=B.factor()[1]
    assert sorted((deg(f),j) for f,j in Fa)==[((1,0),1),((6,7),1),((103,73),1)]
    assert sorted((deg(f),j) for f,j in Fb)==[((7,6),1),((103,73),1)]
    Hx,Fx,Gx=[k for k,j in sorted(Fa,key=lambda t:deg(t[0]))]
    Fz,Gz=[k for k,j in sorted(Fb,key=lambda t:deg(t[0]))]
    assert (Hx/(Hx.leading_coefficient()))==H-1
    # h=1 is separately and exactly replayed by check_center_one_star.py.
    for tag,a,b,dd in [('low-low',Fx,Fz,82),('low-high',Fx,Gz,1121),('high-low',Gx,Fz,1117)]:
        R=hd(strip(res(a,b,backend),gh));assert R.degree()==dd
        print(tag,'exact h projection degree',dd,flush=True)
        cover(R,(a,b),guards,E,tag)
    print('Only the two (103,73) factors intersecting at an unknown point remain; no exclusion inferred there.',flush=True)
