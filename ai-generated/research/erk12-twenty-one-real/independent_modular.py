#!/usr/bin/env python3
"""Independent finite-place check of the literal ERK12 tableau, not an exact-zero proof over Q."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
import gzip, json, sys
from itertools import product
sys.set_int_max_str_digits(0)
f=sys.argv[1] if len(sys.argv)>1 else 'literal21.json.gz'
d=json.load(gzip.open(f,'rt'))
@lru_cache(None)
def parse(s):
    n,m,*_= (s.split('/')+['1'])
    return int(n),int(m)
def cvpoly(v): return tuple(parse(x) for x in v)
def cvfield(v): return tuple(map(cvpoly,v))
P,Sq=map(cvpoly, (d['vpoly'],d['s2']))
A=[[cvfield(x) for x in row] for row in d['A']]
b,c=[[cvfield(x) for x in d[key]] for key in ('b','c')]
bush=cvfield(d['bush'])
assert [len(row) for row in A]==list(range(21)) and len(b)==len(c)==21
@lru_cache(None)
def size(t): return 1+sum(size(x) for x in t)
@lru_cache(None)
def fac(t):
    p=size(t)
    for x in t:p*=fac(x)
    return p
all_t={1:[()]}
for n in range(2,13):
    lower=sorted(x for i in range(1,n) for x in all_t[i])
    def children(rem,j):
        if not rem:
            yield (); return
        for k in range(j,len(lower)):
            t=lower[k]
            if size(t)<=rem:
                for fs in children(rem-size(t),k): yield (t,)+fs
    all_t[n]=list(children(n-1,0))
    assert len(all_t[n])==len(set(all_t[n]))
assert [len(all_t[i]) for i in range(1,13)]==[1,1,2,4,9,20,48,115,286,719,1842,4766]
def prime(p):
    return p>1 and all(p%n for n in range(2,isqrt(p)+1))
def trial():
    for p in range(127,2800):
        if not prime(p):continue
        @lru_cache(None)
        def r(q): return q[0]*pow(q[1],-1,p)%p
        def ev(poly,x):
            z=0
            for q in reversed(poly):z=(z*x+r(q))%p
            return z
        try:
            for v in range(p):
                if ev(P,v) or not sum(j*r(P[j])*pow(v,j-1,p) for j in range(1,len(P)))%p:continue
                sv=ev(Sq,v)
                for s in range(1,p):
                    if s*s%p!=sv:continue
                    def e(f): return (ev(f[0],v)+s*ev(f[1],v))%p
                    mat=[tuple(map(e,row)) for row in A]; bb=[*map(e,b)]; cc=[*map(e,c)]
                    delta=e(bush)
                    if delta: yield p,v,s,mat,bb,cc,delta
        except ValueError:continue
done=set()
for p,v,s,mat,bb,cc,delta in trial():
    if p in done: continue
    done.add(p)
    def mv(w):return tuple(sum(x*y for x,y in zip(row,w))%p for row in mat)
    def bw(w):return sum(x*y for x,y in zip(bb,w))%p
    assert mv([1]*21)==tuple(cc)
    advance={}
    for n,ts in all_t.items():
        for t in ts:
            w=[1]*21
            for ch in t: w=[x*y%p for x,y in zip(w,advance[ch],strict=True)]
            assert bw(w)*fac(t)%p==1,(p,n,t)
            if n<12:advance[t]=mv(w)
    assert (13*bw([pow(x,12,p) for x in cc])-1)%p==delta
    print('prime',p,'v',v,'s',s,'7813 independent ordinary rooted tests passed; nonzero order-13 defect',delta,flush=True)
    if len(done)==2:break
assert len(done)==2
