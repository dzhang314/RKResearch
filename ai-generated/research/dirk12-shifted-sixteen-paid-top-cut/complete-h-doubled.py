#!/usr/bin/env python3
"""All-height h,b count from two guaranteed unit doubled-pin gaps."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from math import prod
from itertools import combinations
from collections import Counter
P=Path(__file__).resolve().parent
E=run_path(str(P/'symmetric-late.py'));U=run_path(str(P/'quick-paid-L.py'));D=run_path(str(P/'divisor-tools.py'))
B=E['banks']; W=E['wts']; I=E['ymom']; poly=E['poly']; extend=D['extend']; paid,unit=U['paid'],U['unit'];off=U['unpaid']
S=U['signed_census']();num=0
for m,C,co,e,dirs in B(0):
    anchors=(Q(0),Q(1),*C);P9=tuple(poly(anchors)); kappa=I((Q(0),*P9),0)
    assert not I(P9,0)
    pins=tuple(r for r in anchors if 2*r-1 in anchors); ne=off(kappa.numerator)
    pp=D['factor'](ne); assert all(unit(x-y) for x,y in combinations(pins,2))
    if len(pins)<len(pp)+2:
        print('UNHANDLED insufficient double pins',','.join(map(str,C)),'pinned moment',kappa,'primes',pp,'pins',pins,flush=True)
        continue
    num+=1
    H=sorted({h for r,s in combinations(pins,2) for x in S if (h:=r+(s-r)*x) not in anchors and 2*h-1 not in anchors and all(ne%off((h-r).numerator)==0 for r in pins)})
    assert all(2*h-1 not in anchors and h!=2*h-1 for h in H)
    print('fixed late',','.join(map(str,C)),'kappa',kappa,'double-pin count',len(pins),'complete h',len(H),flush=True)
    A=Counter()
    for h in H:
        a=2*h-1;t=1-h; fixed=(*anchors,h,a)
        mu=kappa*(1-h-a)
        assert mu==E['prim'](poly(fixed),Q(1))
        if not mu:
            A['silent moving weight']+=1
            w=W(fixed)
            assert all(sum(w[x]*x**k for x in fixed)==Q(1,k+1) for k in range(12))
            if all(paid(v) for v in w.values()) and w[1] and w[h] and w[a] and all(paid(v) for v in (w[h]*t/(2*w[1]),w[a]*t/(2*w[1]),w[a]*t/w[h])):
                A['silent first live passes']+=1; print('UNHANDLED paid silent moving-clock left',h,a,flush=True)
            continue
        M=off(mu.numerator)
        T=[(0,1,1)]+[(q.denominator,-q.numerator,M) for q in fixed]
        L=extend(T,M)
        A['paid b divisors']+=len(L)
        for b in L:
            w=W((*fixed,b));
            if not all(paid(v) for v in w.values()):continue
            A['paid scalars']+=1
            if not w[1] or not w[h] or not w[a]: A['silent scores guard']+=1;continue
            early=(w[h]*t/(2*w[1]),w[a]*t/(2*w[1]),w[a]*t/w[h]);
            if not all(paid(z) for z in early):continue
            A['paid first live']+=1
            y=1-b; da=-w[a]*t**3; db=w[b]*y*(t*t-y*y)/6
            d=(y-t)/4;f=(y/4-d)*db/da;u=(w[b]*y*y/2-d*w[b]*y-2*t*f*w[a])/(t*w[h]);v=(w[b]*y-d*w[b]-f*w[a]-u*w[h])/w[1]
            if all(paid(x) for x in (d,f,u,v)):
                A['paid first two live']+=1;print('candidate',h,a,b,*early,d,f,u,v,flush=True)
    print('complete fixed late arithmetic',dict(A),flush=True)
assert num==14
