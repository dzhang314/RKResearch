#!/usr/bin/env python3
"""Unequal true arithmetic gaps with matching normalized second defects."""
from arithmetic_fast import setup,deg,strip
from check_other_star_rank import certificate,proved
from rear_star_rankloss import C2,res,hd,fast_kernel
from itertools import combinations
from pathlib import Path
from sys import argv
from os import environ

H,U=C2.gens()
def project(phase):
    assert phase in ('A2','A3')
    E,raw,F=setup(phase,True,False,True)
    mult=int(phase[-1])-1
    ph=lambda p:p.compose(H,H-mult*(2-U),U,ctx=C2)
    guards=[ph(q) for q in raw+(F,)]+[U-1,U-2]
    assert all(guards)
    Q=[(k,strip(r,guards)) for k,q in E if (r:=ph(q))]
    return Q,guards,[p for p in guards if deg(p)[1]==0]

if __name__=='__main__':
    lib=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(lib) if lib.exists() else None
    for ph in argv[1:] or ('A2','A3'):
        E,gu,gh=project(ph);P=dict(E)
        print('literal complementary gaps v=2-u',ph,[(k,deg(q)) for k,q in E],flush=True)
        h=None
        tags=[('G',j) for j in ('012','Z','01','P','123','03') if j in P]
        tags+=list(combinations(P,2))
        done=set()
        for i,j in tags:
            if frozenset((i,j)) in done:continue
            done.add(frozenset((i,j)))
            A,B=P[i],P[j]
            if deg(A.gcd(B))[1]>0:continue
            if R:=res(A,B,backend):
                rr=hd(strip(R,gh));h=rr if h is None else h.gcd(rr)
                print(' h projection',i,j,rr.degree(),h.degree(),flush=True)
                if h.degree()<=100:break
        assert h is not None and h.degree()==0
        fs=h.factor()[1]
        print(' h support',h.degree(),[(f.degree(),j) for f,j in fs],flush=True)
        for f,k in fs:
            ans=certificate(f,list(P.values()),gu)
            print(' h factor',f.degree(),k,ans,flush=True)
            assert ans[0] in proved
