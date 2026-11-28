#!/usr/bin/env python3
"""Complete finite per-body paid-head search: no parameter height cutoff."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import gcd,prod
from pathlib import Path
from runpy import run_path
from sympy import factorint
P=run_path(str(Path(__file__).with_name('top-fiber.py')))
pol,M,strip=map(P.get,('poly','mom','strip'))
small=(2,3,5,7,11)
def v(n,p):
    e=0
    while n%p==0:e+=1;n//=p
    return e
def form(f,g):return abs(f.numerator*g.denominator-g.numerator*f.denominator)
def census(C):
    pins=(Q(0),Q(1),*C)
    B=pol(C);M1,M2=[M(B,1,j) for j in (1,2)]
    assert M2
    outside=strip(M2.numerator)
    limiting1=prod(p**(e//2) for p,e in factorint(outside).items())
    limiting2=outside**2
    def bounds(D):
        ds=tuple(form(a,b) for a,b in combinations(D,2))
        return tuple(max(v(k,p) for k in ds) for p in small)
    # Any seven of the eight pins suffice; use the cheapest power array.
    es,choose=min(((bounds(D),D) for D in combinations(pins,7)),
                  key=lambda E:prod(1+e for e in E[0]))
    pf=dict(zip(small,es,strict=True));pf.update({p:2*e for p,e in factorint(outside).items()})
    S=sorted({int(a*prod(p**e for p,e in zip(pf,k,strict=True)))
               for a in (1,-1) for k in product(*(range(e+1) for e in pf.values()))})
    H=set()
    for x,y in combinations(choose,2):
        a,b=x.numerator,x.denominator;c,d=y.numerator,y.denominator
        det=a*d-b*c
        for u in S:
            for w in S:
                n=b*w-d*u
                if n*det<=0 or n%det:continue
                n//=det
                if strip(n)!=1:continue
                m=a*w-c*u
                if m%det:continue
                m//=det
                if gcd(m,n)!=1:continue
                if m==n or limiting1%strip(n-m):continue
                if any((z.denominator*m-z.numerator*n)==0 or
                       limiting2%strip(z.denominator*m-z.numerator*n) for z in pins):continue
                H.add(Q(m,n))
    r={Q(1,1-h):h for h in H}
    L=M1/M2
    paid=[]
    n0=0
    for a,b in combinations(sorted(r),2):
        c=L-a-b
        if c<=b or c not in r:continue
        hs=(r[a],r[b],r[c])
        n0+=1
        X=(*pins,*hs)
        w={x:M(pol(y for y in X if x!=y),0,0)/prod(x-y for y in X if x!=y) for x in X}
        if all(strip(q.denominator)==1 for q in w.values()):
            print('    full paid quadrature',tuple(map(str,hs)),flush=True)
            paid.append(hs)
    print(tuple(map(str,C)),f'{len(S)} signed divisors, {len(H)} exact heads, {n0} reciprocal triples, {len(paid)} paid quadratures',flush=True)
if __name__=='__main__':
    for line in Path(__file__).with_name('bodies120.txt').read_text().splitlines():
        census(tuple(map(Q,line.split(' /')[0].split()[1:])))
