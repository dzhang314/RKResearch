#!/usr/bin/env python3
"""Constant f!=0 with literal arithmetic opener and other D visible in rear."""
from arithmetic_fast import setup,deg,strip
from check_other_star_rank import modulo,prim
from other_star_projection import C2,res,fast_kernel
from flint import nmod_poly,fmpq_poly
from itertools import accumulate
from pathlib import Path
from sympy import isprime
from os import environ
from sys import argv

def outu(P):
    Z=P.to_dict();assert not any(j for i,j,k in Z)
    return C2.from_dict({(i,k):c for (i,j,k),c in Z.items()})
def outh(P):
    D=P.to_dict();assert not any(j for i,j in D)
    return fmpq_poly([D.get((i,0),0) for i in range(int(P.degrees()[0])+1)])
def rows(phase):
    E,raw,F=setup(phase,want_separated=True,constant=True,want_pure=True)
    assert deg(F)[1]==3 and deg(F)[2]==0
    guards=[outu(r) for r in raw if deg(r)[1]==0]
    H=[]
    for k,r in E:
        q=F.resultant(r,'d')
        if q:H.append((k,strip(outu(q),guards)))
    return H,tuple(g for g in guards if deg(g)[1]==0)

def no_u_place(f,P,places):
    for p,h0 in places:
        assert isprime(p)
        try:q=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
        except ValueError:continue
        if q.degree()!=f.degree() or q(h0)!=0 or q.derivative()(h0)==0:continue
        R=[modulo(prim(g),p,h0) for _,g in P]
        full=[k for (k,g),r in zip(P,R) if r.degree()==deg(g)[1]]
        if not full:continue
        G=list(accumulate(R,lambda a,b:a.gcd(b)))
        for ((k,_),q0) in zip(P,G):
            if q0.degree()==0:return (p,h0,k,full)
    return None

PLAN={
 'A2':(232,((18,1),(36,1),(58,1),(120,1)),((13,8),(31,29),(13,7))),
 'A3':(124,((18,1),(18,1),(22,1),(66,1)),((13,5),(13,3),(13,7),(37,26))),
 'S':(178,((6,9),(9,2),(10,4),(66,1)),((13,8),(23,12),(13,3),(19,8))),
}
if __name__=='__main__':
    path=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    kernel=fast_kernel(path) if path.is_file() else None
    for phase in argv[1:] or ('A2','A3','S'):
        P,gu=rows(phase);R=dict(P)
        h0=outh(strip(res(R['G'],R['012'],kernel),gu))
        h1=outh(strip(res(R['G'],R['123'],kernel),gu))
        H=h0.gcd(h1);d,facs,places=PLAN[phase]
        assert H.degree()==d
        ff=H.factor()[1]
        assert tuple(sorted((f.degree(),e) for f,e in ff))==facs
        P=[('G',R['G']),('P',R['P'])]+[(k,g) for k,g in P if k not in ('G','P')]
        print(phase,'h projections',h0.degree(),h1.degree(),'gcd',d,flush=True)
        for f,e in ff:
            w=no_u_place(f,P,places)
            assert w is not None,(phase,f.degree(),e)
            print(' irreducible degree',f.degree(),'multiplicity',e,'stable no-u place',w,flush=True)
