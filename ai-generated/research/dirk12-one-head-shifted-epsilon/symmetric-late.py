#!/usr/bin/env python3
"""Shifted epsilon: all-height early second-clock completion of symmetric late banks."""
from fractions import Fraction as Q
from math import gcd,lcm,prod
from itertools import combinations,permutations
from collections import Counter
from functools import cache
from pathlib import Path
from runpy import run_path
import argparse,json,sys
P=Path(__file__).resolve().parent
T=run_path(str(P/'twelve-mixed-heads.py')); U=run_path(str(P/'one-head-offmesh.py'))
poly,ymom,paid,unpaid,val,cards,prim=map(T.get,('poly','ymom','paid','unpaid','val','cards','prim'));wts=U['weights']

def epsnorm(C):
    # epsilon = -p^2/6 * E, with E moments integral X^j Y for j 1..8.
    assert ymom((Q(0),*poly(C)),1)==0
    return {t:ymom((Q(0),*pol),1)/t for t,pol in zip(C,cards(C),strict=True)}

def earlylate(C,co):
    E=epsnorm(C); U=tuple(x for x in C if x not in co)
    N={}
    for c,d in permutations(U,2):
        if not E[c] or not E[d]:continue
        P=tuple(poly(x for x in C if x not in (c,d)))
        J=ymom((Q(0),*P),3); F=ymom((Q(0),*poly(x for x in C if x!=c)),1)
        assert F and E[c]==F/(c*(c-d)*val(P,c))
        v=c*val(P,c)*J/(6*d*val(P,d)*F)
        if paid(v):N[c,d]=v
    return E,N

def banks(mm):
    for m,copy, p0 in ((8,(5,3),3),(12,(10,6),2)):
        if mm and m!=mm:continue
        core={m//2,*copy,*(m-x for x in copy)};xs=[i for i in range(-2,m//2) if i not in core and i not in (0,m)]
        for r,s in combinations(xs,2):
            C=tuple(Q(i,m) for i in sorted({*core,r,s,m-r,m-s}));co=tuple(Q(j,m) for j in copy)
            if len(C)!=7 or any(c in (0,1) for c in C):continue
            D,N=earlylate(C,co)
            if not all(paid(v) for v in D.values()) or not N:continue
            yield m,C,co,D,N

def hunt(width,m0,source,height=0):
    H=run_path(str(source));extend=H['extend']; J=[];S=Counter()
    for m,C,co,E,choices in banks(m0):
        print('symmetric late',C,'copies',co,'paid first-two late directions',len(choices),flush=True)
        S['paid shifted banks']+=1
        HH={Q(i,m) for i in range(-width,m+width+1)}
        if height and all(0<x<1 for x in C):
            HH|={Q(i,j) for j in range(1,height+1) for i in range(-height,height+1) if paid(Q(i,j))}
        for h in sorted(HH):
            a=2*h-1;p=1-h
            if len({Q(0),Q(1),h,a,*C})!=11:continue
            fixed=(Q(0),Q(1),h,a,*C);mu=prim(poly(fixed),Q(1));assert paid(mu)
            if not mu:S['free moving zero score']+=1;continue
            M=unpaid(mu.numerator); A=[(0,1,1)]+[(v.denominator,-v.numerator,M) for v in fixed]
            cand=extend(A,M); S['paid first time choices']+=1;S['individual full-height b candidates']+=len(cand)
            if len(cand)>10000:print('large b superset',h,a,len(cand),flush=True)
            for b in cand:
                if b in fixed:continue
                w=wts((*fixed,b));
                if not all(paid(v) for v in w.values()):continue
                S['paid score grids']+=1
                if not w[1] or not w[h] or not w[a] or not w[b]:continue
                flow=(w[h]*p/(2*w[1]),w[a]*p/(2*w[1]),w[a]*p/w[h]);
                if not all(paid(t) for t in flow):continue
                S['paid true first']+=1
                y=1-b
                if y in (p,2*p,0): S['degenerate b guards']+=1;continue
                db=w[b]*y*(p*p-y*y)/6; da=-w[a]*p**3
                d=(y-p)/4; f=(y/4-d)*db/da; u=(w[b]*y*y/2-d*w[b]*y-2*p*f*w[a])/(p*w[h]);v=(w[b]*y-d*w[b]-f*w[a]-u*w[h])/w[1]
                if not all(paid(c) for c in (d,f,u,v)):continue
                S['paid true second']+=1
                B=tuple(sorted((*C,a,b)));A1={x:-p*p*E.get(x,Q(0))/6+w[x]*(p*p*(1-x)-(1-x)**3)/6 for x in B}
                assert A1[a]==da and A1[b]==db
                assert all(paid(q) for q in A1.values())
                M=lcm(*(q.denominator for q in (*B,h)))
                ans=dict(m=M,body=[int(q*M) for q in B],heads=[int(h*M)],first=int(a*M),second=int(b*M),delta={str(int(q*M)):str(v) for q,v in A1.items()},copies=[[str(z) for z in co]+[3]],allowedFirstLate=[[str(c),str(d),str(v)] for (c,d),v in choices.items()])
                J.append(ans);print('PAID FIRST TWO BODIES',ans,'early taps',flow,(d,f,u,v),flush=True)
        print('current shifted totals',dict(S),flush=True)
    print('shifted all-height fixed h/a census',dict(S),'seeds',len(J),flush=True)
    Path('symmetric-late-candidates-'+str(m0)+'-'+str(height)+'.json').write_text(json.dumps(J,separators=(',',':'))+'\n')

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--m',type=int,default=0);p.add_argument('--width',type=int,default=6);p.add_argument('--height',type=int,default=0);p.add_argument('--source',default=str(P/'divisor-tools.py'));a=p.parse_args();hunt(a.width,a.m,Path(a.source),a.height)
