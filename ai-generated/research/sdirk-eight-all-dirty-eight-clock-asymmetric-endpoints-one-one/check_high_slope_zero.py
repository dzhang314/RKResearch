#!/usr/bin/env python3
"""Complete finite characteristic-zero fibres of the exceptional high affine slope."""
from arithmetic_high_h_line import *
from arithmetic_high_regular import true_rows
from arithmetic_distinct_axis_equal_width import squared,graph_at
from rear_star_rankloss import res,hd,fast_kernel
from check_other_star_rank import certificate,proved,primitive,prim,modulo
from flint import nmod_poly
from os import environ
from pathlib import Path
from functools import reduce

if __name__=='__main__':
    U,V=fold();_,_,I,gs,W=project();A,B=normalized_line(U,V,W)
    xx,yy=squared(A),squared(B)
    Z=list(map(squared,gs+[I]))
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(so) if so.is_file() else None
    H=hd(strip(res(xx,yy,backend),[f for f in Z if not deg(f)[1]]))
    ff=H.factor()[1]
    assert H.degree()==2196
    assert sorted((f.degree(),e) for f,e in ff)==[(1,20),(1,26),(1,30),(1,35),(3,9),(3,9),(3,9),(3,24),(159,1),(754,1),(1019,1)]
    needed=[xx,yy,squared(W),squared(W.derivative('p')),squared(W.derivative('q'))]
    for f,e in ff:
        if f.degree()!=1019:
            ans=certificate(f,needed,Z)
            print('slope-zero p-field',f.degree(),e,ans,flush=True)
            assert ans[0] in proved
            continue
        assert e==1
        ell,pi=13,3
        f0=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,ell)%ell for c in f.coeffs()],ell)
        assert f0.degree()==1019 and not f0(pi) and f0.derivative()(pi)
        E=[modulo(prim(Q),ell,pi) for Q in needed]
        assert any(e.degree()==deg(v)[1] for e,v in zip(E,needed))
        assert reduce(lambda a,b:a.gcd(b),E)==nmod_poly([1,1],ell)
        qq=12;r=s=8
        x=nmod_poly([0,1],ell)
        assert nmod_poly([qq,-pi,1],ell)==(x-r)**2 and s==pi-r+ell
        pure=[graph_at(primitive(Q),pi,qq,ell) for Q in (U,V)]
        assert [q.degree() for q in pure]==[6,6] and pure[0].gcd(pure[1])==nmod_poly([12,7,1],ell)
        for role in ('A2','A3'):
            actual=true_rows(role)
            rows=pure+[graph_at(primitive(Q),r,s,ell) for Q in actual.values()]
            assert [deg(Q)[0] for Q in actual.values()]==[19,25,25]
            assert [q.degree() for q in rows]==[6,6,19,23,25]
            assert reduce(lambda a,b:a.gcd(b),rows).degree()==0
            print('degree1019 actual role',role,'simple (ell,p,q,r,s)=(13,3,12,8,8), full h degree and unit gcd',flush=True)
