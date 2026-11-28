#!/usr/bin/env python3
"""Literal signed offset-matching branches, excluding equal gaps handled separately."""
from arithmetic_fast import setup,deg,strip
from check_other_star_rank import certificate,proved
from rear_star_rankloss import C2,res,hd,fast_kernel
from itertools import combinations
from pathlib import Path
from flint import fmpq
from functools import cache
from sys import argv
from os import environ

H,U=C2.gens()
@cache
def original(phase):return setup(phase,True,False,True)
def project(phase,ratio):
    assert phase in ('A2','A3')
    E,raw,F=original(phase)
    mult=int(phase[-1])-1
    ph=lambda p:p.compose(H,H-mult*ratio*U,U,ctx=C2)
    guards=[ph(q) for q in raw+(F,)]+[U-1,U-2]
    assert all(guards)
    Q=[(k,strip(r,guards)) for k,q in E if (r:=ph(q))]
    return Q,guards,[p for p in guards if deg(p)[1]==0]

PLAN={
 ('-1','A2'):(3,[(3,1)]),('-1','A3'):(7,[(3,1),(4,1)]),
 ('2','A2'):(15,[(3,1),(12,1)]),('2','A3'):(3,[(3,1)]),
 ('1/2','A2'):(18,[(3,1),(4,2),(7,1)]),('1/2','A3'):(3,[(3,1)]),
 ('-2','A2'):(3,[(3,1)]),('-2','A3'):(3,[(3,1)]),
 ('-1/2','A2'):(10,[(3,1),(7,1)]),('-1/2','A3'):(3,[(3,1)]),
}
if __name__=='__main__':
    lib=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(lib) if lib.exists() else None
    for ctx in argv[1:] or ('-1','2','1/2','-2','-1/2'):
      ratio=fmpq(ctx)
      for ph in ('A2','A3'):
        E,gu,gh=project(ph,ratio);P=dict(E)
        print('actual signed offset match',ctx,ph,[(k,deg(q)) for k,q in E],flush=True)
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
        assert h is not None
        fs=h.factor()[1]
        assert (h.degree(),sorted((f.degree(),k) for f,k in fs))==PLAN[ctx,ph]
        print(' h support',h.degree(),[(f.degree(),j) for f,j in fs],flush=True)
        for f,k in fs:
            ans=certificate(f,list(P.values()),gu)
            print(' h factor',f.degree(),k,ans,flush=True)
            assert ans[0] in proved
