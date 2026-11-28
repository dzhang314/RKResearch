#!/usr/bin/env python3
"""Exact two-head/eight-body AP-start arithmetic for compressed DIRK12."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from collections import Counter
from math import factorial,prod
import argparse,json
from pathlib import Path

D=factorial(12)
@cache
def pc(xs):
    f=[1]
    for a in xs:f=[x-a*y for x,y in zip([0]+f,f+[0],strict=True)]
    return f
@cache
def mom(m,B):
    P=pc(B)
    def v(j):return sum(a*m**k*(factorial(j)*D//prod(range(k+2,k+j+3))) for k,a in enumerate(P))
    return tuple(v(j) for j in (1,2,3))

def mesh(M,W):
    seen=set()
    for m in range(1,W):
        for a in range(m-W+1,1):
            pool=tuple(range(a,a+W));pins={0,m}
            for T in combinations((x for x in pool if x not in pins),10):
                if (m,T) not in seen:seen.add((m,T));yield m,T

def run(W):
    found=[];cnt=Counter()
    for m,T in mesh(D,W):
        copy=tuple((5*q,k*q,k) for k in (3,) for q in range(-5,6) if q and 5*q in T and k*q in T)
        copy+=tuple((10*q,3*q,0) for q in range(-2,3) if q and 10*q in T and 3*q in T)
        if not copy:continue
        cnt['grids']+=1
        for j,k in combinations(T,2):
            B=tuple(x for x in T if x not in (j,k));copy2=tuple(c for c in copy if c[0] in B and c[1] in B)
            if not copy2:continue
            cnt['body-head arrangements']+=1
            a,b=2*m-j-k,(m-j)*(m-k)
            for i in B:
                valid=[C for C in copy2 if i not in C[:2]]
                if not valid:continue
                r,s,t=mom(m,tuple(x for x in B if x!=i))
                cnt['chronological first bodies']+=1
                v=m*a*(3*(m-i)*s-2*m*t)-3*b*(m-i)*r
                if v and t:continue
                C0=[(Q(z,m),Q(u,m),e) for z,u,e in valid]
                item=dict(m=m,body=B,heads=(j,k),first=i,copies=[(str(z),str(u),e) for z,u,e in C0],zero_offset=(t==0),gate=v)
                found.append(item)
                print('zero offset' if t==0 else 'exact first body gate',item,flush=True)
    print('whole survey',W,dict(cnt),'candidates',len(found),flush=True)
    Path('ap-candidates-'+str(W)+'.json').write_text(json.dumps(found,separators=(',',':'))+'\n')
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--width',type=int,default=13);A=p.parse_args();run(A.width)
