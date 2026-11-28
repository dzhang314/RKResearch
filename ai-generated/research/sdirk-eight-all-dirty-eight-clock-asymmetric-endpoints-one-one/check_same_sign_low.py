#!/usr/bin/env python3
"""Closes the low factor of the true same-sign parity norm, leaving high/high."""
from same_sign_core import *
from flint import fmpq_poly
from check_rear_star_quadratic_low import dproject,cover
if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    so2=Path(environ.get('RK_BIMP_LIB','/tmp/astra-sdirk8-bicrt.so'))
    backend=fast_kernel(so) if so.exists() else None
    bi=so2 if so2.exists() else None
    Delta,adj,E,gu,D,*_=prepare();R=dict(E)
    hiu=C2.gen(1)
    guards=gu+[D,toHU(pure(Delta,adj)[2].n),hiu-1,hiu-2]
    gh=[g for g in guards if deg(g)[1]==0]
    J,M,P,*_=necessary(R,guards,D)
    j=J.factor()[1]
    assert sorted((deg(f),k) for f,k in j)==[((5,3),1),((87,59),1)]
    q0=next(f for f,k in j if deg(f)==(5,3))
    pro=[strip(dproject(R['P'],R[k],bi),guards) for k in ('X','Z')]
    high=[next(f for f,k in Q.factor()[1] if deg(f)==(103,73)) for Q in pro]
    cand=hd(strip(res(q0,high[0],backend),gh))
    print('same-sign low h degree',cand.degree(),[(f.degree(),e) for f,e in cand.factor()[1]],flush=True)
    covered=cand
    f0=fmpq_poly([-1,1])
    while not covered%f0:covered=covered//f0
    if covered.degree():
        cover(covered,(q0,*high),guards,E,'same-sign low')
    print('Only the common high/high and (87,59) intersection remains.',flush=True)
