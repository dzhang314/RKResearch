#!/usr/bin/env python3
"""True u=1 or 2 front arithmetic with genuine affine F and other D visible."""
from arithmetic_fast import setup,deg,strip
from other_star_projection import C2,fast_kernel,res,hd
from check_other_star_rank import certificate,proved
from pathlib import Path
from os import environ
from sys import argv
from itertools import combinations

def specialise(P,u):
    r={}
    for (i,j,k),x in P.to_dict().items():r[i,j]=r.get((i,j),0)+x*u**int(k)
    return C2.from_dict({ij:c for ij,c in r.items() if c})
def h_safe(P,guard,kernel):
    H=None;R=dict(P)
    if R['G'].degrees()[1]>0:
        seq=[('G',k) for k in ('012','Z','01','P','123','03') if k in R]
    else:seq=[]
    seq+=list(combinations(R,2))
    seen=set()
    for i,j in seq:
        if frozenset((i,j)) in seen:continue
        seen.add(frozenset((i,j)));A,B=R[i],R[j]
        if deg(A.gcd(B))[1]>0:continue
        if rr:=res(A,B,kernel):
            s=hd(strip(rr,guard));H=s if H is None else H.gcd(s)
            print(' h projection',i,j,s.degree(),H.degree(),flush=True)
            if H.degree()<=60:return H
    assert H is not None
    return H
if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    kernel=fast_kernel(so) if so.exists() else None
    for lr in argv[1:] or ('S','A3','A2'):
        E,gu,F=setup(lr,True,False,True)
        for u in (1,2):
            R=[(k,specialise(r,u)) for k,r in E]
            guard=[specialise(r,u) for r in gu+(F,)]
            if not all(guard):
                print(lr,u,'identically zero true guard',guard.index(next(g for g in guard if not g)),flush=True)
                continue
            gs=[g for g in guard if deg(g)[1]==0]
            P=[(k,strip(r,guard)) for k,r in R if r]
            print('affine literal front linear T',lr,u,[(k,deg(r)) for k,r in P],flush=True)
            H=h_safe(P,gs,kernel)
            ff=H.factor()[1];print(' H degree/factors',H.degree(),[(f.degree(),k) for f,k in ff],flush=True)
            for f,e in ff:
                ans=certificate(f,[r for _,r in P],guard)
                print('  h degree',f.degree(),e,ans,flush=True)
                assert ans[0] in proved
