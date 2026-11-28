#!/usr/bin/env python3
"""Exact optional Lobatto collapse primes for complete raw U family."""
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
from runpy import run_path
import sympy as S
from math import prod,isqrt
import json,sys
DATA=Path(sys.argv[1]) if len(sys.argv)>1 else Path('last-clock-candidates.json')
T=run_path(str(Path(__file__).with_name('residue-mixed.py')))
R13={}
FNS=(
(1,-14,36,-14,1),
(8,-72,168,-132,33),
(33,-132,168,-72,8),
(121,-2178,13618,-39006,54990,-39006,13618,-2178,121),
)
def hom(P,m,n):
 return sum(c*m**(len(P)-i-1)*n**i for i,c in enumerate(P))
@lru_cache(None)
def split(p):
    if p<=12:return []
    P=S.sqrt_mod(240,p,all_roots=True)
    if len(P)!=2:
        assert not P and pow(240,(p-1)//2,p)==p-1
        return []
    assert len(set(P))==2 and all(a*a%p==240%p for a in P)
    v=[(30+r)*pow(66,-1,p)%p for r in P]
    z=[S.sqrt_mod(s,p,all_roots=True) for s in v]
    if any(len(q)!=2 for q in z):
        assert any(pow(a,(p-1)//2,p)==p-1 for a in v)
        return []
    assert all(len(set(q))==2 and all(t*t%p==a for t in q) for a,q in zip(v,z,strict=True))
    return sorted({pow(2,-1,p), *((1+int(t))*pow(2,-1,p)%p for w in z for t in w)})
@lru_cache(None)
def factor(f):
    v=abs(f)
    assert v
    for p in (2,3,5,7,11):
        while not v%p:v//=p
    d=S.factorint(v,limit=100000)
    assert prod(int(p)**e for p,e in d.items())==v
    return {int(p) for p in d if trial_prime(p)}, {int(p) for p in d if not trial_prime(p)}

@lru_cache(None)
def trial_prime(p):
    return p==2 or (p>2 and p%2 and all(p%d for d in range(3,isqrt(p)+1,2)))

A=json.loads(DATA.read_text())['released mini']
for p in range(2,13):
    if p!=13:
        R13[p]=[key for key in T['census'](13,p)[2]]
J=[]
for P in A:
    U=Q(P['U']);r=-U
    k=T['red'](r,13)
    if not R13.get(k):
        print(r,'removed by p13',k,flush=True);continue
    hit,unknown=set(),set()
    for f in FNS:
        H,G=factor(hom(f,r.numerator,r.denominator))
        hit|=H;unknown|=G
    forced=set(P['requires_full_split_primes'])
    mids=[]
    for p in sorted(hit-forced):
        V=split(p)
        if not V:continue
        m=T['red'](r,p)
        if m in (0,1):continue
        X=[x for x in V if x*m%p in V]
        if X:
            mids.append((p,V,X))
    print(r,'p13',k,'forced',sorted(forced),'optional',[(p,z) for p,V,z in mids], 'unfactored',sorted(unknown),flush=True)
    J.append(dict(U=str(U),r=str(r),forced=[(p,split(p)) for p in sorted(forced)],optional=mids,
                  unknown=sorted(unknown),mod13=R13[k]))
Path('released-u-ratio-primes.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
q=S.Symbol('q');r=S.Symbol('r')
L5=lambda x:(2*x-1)*(66*x**4-132*x**3+84*x**2-18*x+1)
def mp(t):return sum(c*r**(len(t)-i-1) for i,c in enumerate(t))
assert S.expand(S.resultant(L5(q),L5(r*q),q)-1254528*(r-1)**5*prod(mp(t) for t in FNS))==0
print('exact symbolic Lobatto ratio resultant verified')
print('retained p13',len(J),'at most one optional without unknown',sum(len(y['optional'])<=1 and not y['unknown'] for y in J))
