#!/usr/bin/env python3
"""Exact one-head/nine-body AP search with a paid free cubic offset mode."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from collections import Counter
from math import factorial,prod,lcm
from pathlib import Path
from runpy import run_path
import argparse,json
import early5 as E
A=run_path(str(Path(__file__).with_name('two-head-ap.py')))
mesh,pc,mom=map(A.get,('mesh','pc','mom')); D=factorial(12); D0=lcm(*range(1,13))
@cache
def wt(m,pts):
    return {i:Q(sum(v*m**k*(D0//(k+1)) for k,v in enumerate(pc(tuple(j for j in pts if j!=i)))),D0*prod(i-j for j in pts if j!=i)) for i in pts}

def rawDelta(m,body,a,w):
    C=tuple(x for x in body if x!=a); p=Q(m-a,m); d=-w[a]*p**3/8
    ans={a:d}
    for i in C:
        B=tuple(b for b in C if b!=i); U=mom(m,B)[2]; denom=i*prod(i-b for b in B)
        ans[i]=(-Q(m*U,6*D)-a*d*prod(a-b for b in B))/denom
    return ans

def run(W):
    C=Counter(); J=[]
    for m,T in mesh(D,W):
        if not E.paid(Q(1,m)):continue
        copy=tuple((5*q,3*q,3) for q in range(-5,6) if q and 5*q in T and 3*q in T)
        if not copy:continue
        C['grids']+=1
        for h in T:
            a=2*h-m
            if a not in T or (not any(h not in k[:2] and a not in k[:2] for k in copy)):continue
            C['first clock double']+=1
            w=wt(m,tuple(sorted((0,m,*T)))); p=Q(m-h,m)
            if not all(E.paid(x) for x in w.values()):continue
            C['paid scalar']+=1
            if not w[m] or not E.paid(w[h]*p/(2*w[m])):continue
            C['paid terminal tap']+=1
            if not w[a]:continue
            body=tuple(x for x in T if x!=h); delta=rawDelta(m,body,a,w)
            if not all(E.paid(q) for q in delta.values()):continue
            C['paid offset']+=1
            for b in body:
                if b==a:continue
                active=[k for k in copy if h not in k[:2] and a not in k[:2] and b not in k[:2]]
                if not active:continue
                y=Q(m-b,m);g=delta[b]
                if g and g!=w[b]*y*(p*p-y*y)/6:continue
                J.append(dict(m=m,body=body,heads=(h,),first=a,second=b,delta={str(k):str(v) for k,v in delta.items()},copies=[(str(Q(z,m)),str(Q(u,m)),3) for z,u,_ in active],second_offset_zero=not g))
                print('actual paid terminal, free Δ and second gate',J[-1],flush=True)
    print('one-head whole survey',W,dict(C),'candidates',len(J),flush=True)
    Path('one-head-ap-candidates-'+str(W)+'.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--width',type=int,default=13);A=p.parse_args();run(A.width)
