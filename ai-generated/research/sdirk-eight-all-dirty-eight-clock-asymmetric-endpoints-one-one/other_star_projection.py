#!/usr/bin/env python3
"""Exact, bounded CRT projections on the rank-regular front-star phase."""
from other_star_regular import *
from check_other_star_rank import prim,certificate,proved
from flint import fmpz_mpoly_ctx
from pathlib import Path
from itertools import combinations
from os import environ
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final'))
from guarded_crt import fast_kernel,resultant
Cz=fmpz_mpoly_ctx.get(('h','d'),ordering='lex')
def res(A,B,residue):
    if not max(deg(A)[1],deg(B)[1]):return None
    r=resultant(*(Cz.from_dict(prim(t)) for t in (A,B)),residue=residue)
    return C2.from_dict({k:v for k,v in r.to_dict().items()})
def h_candidates(E,gh,residue=None,limit=80):
    acc=None
    for i,t in E:
        if deg(t)[1]==0:
            p=hd(strip(t,gh));acc=p if acc is None else acc.gcd(p)
    for (i,A),(j,B) in sorted(combinations(E,2),key=lambda t:deg(t[0][1])[0]*deg(t[1][1])[1]+deg(t[0][1])[1]*deg(t[1][1])[0]):
        if acc is not None and acc.degree()<=limit:break
        if R:=res(A,B,residue):
            H=hd(strip(R,gh));acc=H if acc is None else acc.gcd(H)
            print(' h projection',i,j,H.degree(),'new gcd',acc.degree(),flush=True)
    assert acc is not None
    return acc

if __name__=='__main__':
    so=environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so');kernel=fast_kernel(so) if Path(so).exists() else None
    for lr in sys.argv[1:] or ('A2','A3','S'):
        print('front star rank regular',lr,flush=True)
        G,eq,gu,E,gd,gh=rows_regular(lr)
        H=h_candidates(E,gh,kernel,limit={'A2':105,'A3':90,'S':80}[lr])
        print('exact h factors',[(f.degree(),e) for f,e in H.factor()[1]],flush=True)
        for f,e in H.factor()[1]:
            ans=certificate(f,[r for _,r in E],gd)
            print(' h factor',f.degree(),e,ans,flush=True)
            assert ans[0] in proved
