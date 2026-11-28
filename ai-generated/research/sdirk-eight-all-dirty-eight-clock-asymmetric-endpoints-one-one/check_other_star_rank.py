#!/usr/bin/env python3
"""Exact rank-zero front-star overlap and two-tier good-place uniqueness."""
from star_other import *
from pathlib import Path
import sys
from itertools import combinations
from functools import reduce
from math import gcd,lcm
from sympy import primerange
from flint import nmod_poly
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-one'))
from phase_core import certificate,prim,modulo
from check_visible_a import proved
C2=fmpq_mpoly_ctx.get(('h','d'),ordering='lex')
def split(P,k=0):return C2.from_dict({(i,j):a for (i,j,r),a in P.to_dict().items() if r==k})
def hd(P):
    D=P.to_dict();assert all(j==0 for i,j in D)
    return fmpq_poly([D.get((i,0),0) for i in range(int(P.degrees()[0])+1)])
def primitive(P):
    T=P.to_dict();l=lcm(*(int(a.denominator) for a in T.values()));Z={ix:l*int(x.numerator)//int(x.denominator) for ix,x in T.items()};g=reduce(gcd,Z.values())
    return {ix:x//g for ix,x in Z.items()}
def mod_pair(E,p,h0,d0):
    P=[0]*(max(k for i,j,k in E)+1)
    for (i,j,k),v in E.items():P[k]=(P[k]+v*pow(h0,int(i),p)*pow(d0,int(j),p))%p
    return nmod_poly(P,p)
def good_rank_place(f,E,gs,eq):
    E0=list(map(prim,E));gs0=list(map(prim,gs));eq0=list(map(primitive,eq))
    for p in map(int,primerange(11,2200)):
        try:P=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
        except ValueError:continue
        if P.degree()!=f.degree():continue
        for h0,e in P.roots():
            if e!=1:continue
            h0=int(h0);S=[modulo(Q,p,h0) for Q in E0]
            if not any(t.degree()==int(r.degrees()[1]) for t,r in zip(S,E)):continue
            g=reduce(lambda a,b:a.gcd(b),S)
            if g.degree()==0:return ('h place no d',p,h0,[s.degree() for s in S])
            if g.degree()!=1:continue
            d0=int(g.roots()[0][0]);R=[mod_pair(Q,p,h0,d0) for Q in eq0]
            if not any(t.degree()==deg(r)[2] for t,r in zip(R,eq)):continue
            w=reduce(lambda a,b:a.gcd(b),R)
            if w.degree()==0:
                return ('h,d place no U',p,h0,d0,tuple(s.degree() for s in S),
                    tuple(r.degree() for r in R),tuple(i for i,G in enumerate(gs0) if not modulo(G,p,h0)(d0)))
    return None

if __name__=='__main__':
    for phase in (sys.argv[1:] or ('A2','A3','S')):
        G,r0,gu,_=setup_other(phase);eq=tuple(q for _,_,q in r0);gs=[split(q) for q in gu if not deg(q)[2]]
        gh=[q for q in gs if q.degrees()[1]==0]
        E=tuple(strip(split(G,i),gs) for i in (0,1))
        H=hd(strip(E[0].resultant(E[1],'d'),gh))
        print('front star rank loss',phase,'exact H factors',H.degree(),[(r.degree(),e) for r,e in H.factor()[1]],flush=True)
        for f,e in H.factor()[1]:
            v=good_rank_place(f,E,gs,eq) if f.degree() in (78,33,30) else None
            if v is None:v=certificate(f,E,gs)
            assert v[0] in proved or v[0] in ('h place no d','h,d place no U'),(phase,f.degree(),v)
            print(' h degree',f.degree(),'mult',e,v,flush=True)
