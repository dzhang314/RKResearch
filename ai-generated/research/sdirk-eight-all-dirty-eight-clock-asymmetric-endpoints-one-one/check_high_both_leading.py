#!/usr/bin/env python3
"""The high singular curve with simultaneous nominal h-sixth loss."""
from arithmetic_high_h_line import *
from arithmetic_distinct_axis_equal_width import squared
from rear_star_rankloss import res,hd,fast_kernel
from check_other_star_rank import certificate,proved,primitive,prim,modulo
from arithmetic_distinct_axis_equal_width import graph_at
from flint import fmpq_poly,nmod_poly
from os import environ
from pathlib import Path
if __name__=='__main__':
    U,V=fold();hh,p,q=C0.gens()
    _,_,I,gs,W=project();Gs=gs+[I]
    A0,B0=(by_h(z)[6] for z in (U,V))
    A,B=(squared(strip(z,Gs)) for z in (A0,B0))
    D=squared(W);gu=list(map(squared,Gs))
    print('both h-sixth leading forms',deg(A),deg(B),flush=True)
    lib=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    be=fast_kernel(lib) if lib.is_file() else None
    rr=res(A,B,be)
    H=hd(strip(rr,[x for x in gu if not deg(x)[1]]))
    print('p support',H.degree(),[(f.degree(),k,str(f) if f.degree()<=3 else None) for f,k in H.factor()[1]],flush=True)
    fs=H.factor()[1]
    assert H.degree()==21 and sorted((f.degree(),k) for f,k in fs)==[(1,1),(1,1),(1,2),(1,2),(3,1),(3,1),(3,1),(3,2)]
    special=fmpq_poly([1,9,6,1])
    seen=False
    for f,k in fs:
        if f/f.leading_coefficient()!=special:
            c=certificate(f,[A,B,D],gu)
            print('p factor',f.degree(),k,c,flush=True)
            assert c[0] in proved
            continue
        assert k==1 and not seen;seen=True
        ell,p0=17,8
        t=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,ell)%ell for c in f.coeffs()],ell)
        assert t.degree()==3 and t(p0)==0 and t.derivative()(p0)!=0
        QQ0=[modulo(prim(P),ell,p0) for P in (A,B,D)]
        assert any(q.degree()==deg(P)[1] for q,P in zip(QQ0,(A,B,D)))
        assert QQ0[0].gcd(QQ0[1]).gcd(QQ0[2])==nmod_poly([14,1],ell)
        U0,V0=(graph_at(primitive(g),p0,3,ell) for g in (U,V))
        assert (U0.degree(),V0.degree())==(5,4)
        assert U0.gcd(V0).degree()==0
        print('terminal cubic: simple (ell,p,q)=(17,8,3), actual h degrees <=5; full retained h degree five and joint gcd1',flush=True)
    assert seen
