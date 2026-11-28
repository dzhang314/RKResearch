#!/usr/bin/env python3
"""All-height check of the six paid linear early-time profiles; other ten die at the top cut."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from math import isqrt
import json
P=Path(__file__).resolve().parent
V=run_path(str(P/'symmetric-late.py')); U=run_path(str(P/'quick-paid-L.py')); D=run_path(str(P/'divisor-tools.py'))
W,I,POLY,paid=map(V.get,('wts','ymom','poly','paid')); signed,unit,off=map(U.get,('signed_census','unit','unpaid'))
S=signed();X=Counter();seen=[];Q16=json.loads((P/'shifted-paid-e1.json').read_text());assert len(Q16)==16
for e in Q16:
    C=tuple(map(Q,e['C'])); gate=sorted({Q(t[2]) for t in e['gates']})
    if not gate:X['no paid early sum']+=1;continue
    assert len(gate)==1
    L=gate[0];X['paid early sum']+=1
    A=(Q(0),Q(1),*C); p=tuple(POLY(A));kappa=I((Q(0),*p),0); assert not I(p,0) and I((Q(0),Q(0),*p),0)==kappa
    N=off(kappa.numerator); G=D['factor'](N)
    assert all(q>12 and all(q%d for d in range(2,isqrt(q)+1)) for q in G)
    pins=tuple(r for r in A if 2*r-1 in A); assert len(pins)>=len(G)+2 and all(unit(x-y) for x,y in combinations(pins,2))
    H={h for r,s in combinations(pins,2) for v in S if (h:=r+(s-r)*v) not in A and 2*h-1 not in A and all(N%off((h-r).numerator)==0 for r in pins)}
    F=Counter()
    for h in H:
        a=2*h-1; t=1-h;b=4-3*h-L
        assert paid(b)
        if b in (*A,h,a):continue
        F['distinct complete clocks']+=1
        w=W((*A,h,a,b));
        if not all(paid(v) for v in w.values()):continue
        F['paid scalar weights']+=1
        print('  literal paid scalar h,a,b with scores 1,h,a,b:',h,a,b,*[w[x] for x in (Q(1),h,a,b)],flush=True)
        if not w[1] or not w[h] or not w[a]:
            print('  earliest impossible zero score with genuine first body',flush=True); continue
        flow=(w[h]*t/(2*w[1]),w[a]*t/(2*w[1]),w[a]*t/w[h]);
        if not all(paid(v) for v in flow):
            print('  strict early taps (head-terminal, first-terminal, first-head):',*flow,flush=True);continue
        F['paid first gates']+=1
        y=1-b
        ba=w[b]*y*(y-t)*(y+t)/(24*w[a]*t*t)
        bh=-w[b]*y*(y-4*t)*(y+t)/(12*w[h]*t*t)
        b0=w[b]*(6*t**3+11*t*t*y-6*t*y*y+y**3)/(24*w[1]*t*t)
        # Do not discard Delta_b=0: then either wb=0 or y=-t (genuine distinct sites),
        # and the displayed strict taps remain consequences on wb != 0, or can all be zero on wb=0.
        if all(paid(v) for v in (ba,bh,b0)):
            F['paid second gates']+=1; print('SURVIVOR',C,L,h,a,b,'actual strict early taps',flow,(ba,bh,b0),flush=True)
    print('late',','.join(map(str,C)),'early sum',L,'complete head candidates',len(H),dict(F),flush=True)
    X.update(F)
assert X['no paid early sum']==10 and X['paid early sum']==6
assert not X['paid second gates']
print('all 16 closed:',dict(X))
