#!/usr/bin/env python3
"""Exact tangent old prefix, scaled so the first copy clock is one."""
from fractions import Fraction as Q
from math import prod,gcd,lcm
from functools import lru_cache
from pathlib import Path
import sys,json
s_pr=(2,3,5,7,11)
critical=(13,17,19,23,29)
def strip(n):
    n=abs(n)
    if not n:return 0
    for p in s_pr:
        while n%p==0:n//=p
    return n
def paid(x):return strip(Q(x).denominator)==1
def ordp(x,p):
    x=Q(x)
    if x==0:return 10000
    def v(n):
        i=0
        while n%p==0:i+=1;n//=p
        return i
    return v(x.numerator)-v(x.denominator)
def rmod(x,p):return x.numerator*pow(x.denominator,-1,p)%p
def poly(xs):
    f=[Q(1)]
    for x in xs:
        g=[Q(0)]*(len(f)+1)
        for i,v in enumerate(f):g[i]-=x*v;g[i+1]+=v
        f=g
    return f
def val(f,x):
    r=Q(0)
    for v in f[::-1]:r=r*x+v
    return r
def prim(f):return [Q(0)]+[v/(i+1) for i,v in enumerate(f)]
def card(xs):
    return [[a/prod(x-y for y in xs if y!=x)
           for a in poly(y for y in xs if y!=x)] for x in xs]
ds=((),(0,1),(0,1,2),(0,2,3),(0,2,3,4),(0,3,4,5),
    (0,3,4,5,6),(0,3,4,5,7),(0,5,6,7,8))
def ratios(a):
    a=Q(a)
    if a==Q(1,2):return None
    d=(3-5*a)/(5-10*a)
    S=(5*a*a-3*a)/(2*a-1)
    if S in (0,-1,2):return None
    D=4*S*S-12*S-1
    assert D # discriminant 160, nonsquare over Q
    z=10*S*(S-2)/D
    s=5*S*(S-2)*(2*S-1)/((S+1)*D)
    t=S-s
    if t==s or z in (0,2*t,2*s):return None
    return d,S,z,t,s
def prefix_general(a,z,t,s):
    a,z,t,s=map(Q,(a,z,t,s))
    if a==Q(1,2) or not z:return None
    d=(3-5*a)/(5-10*a)
    C=tuple(u/z for u in (0,a/4,a/2,a,d,1,t,s,z))
    if any(len(set(C[j] for j in D))!=len(D) for D in ds):return None
    A=[[Q(0)]*len(C) for _ in C]
    for i,D in enumerate(ds):
        for j,L in zip(D,card(tuple(C[j] for j in D)),strict=True):
            A[i][j]=val(prim(L),C[i])
    assert all(sum(r)==c for r,c in zip(A,C,strict=True))
    return C,A
@lru_cache(None)
def prefix(a):
    abc=ratios(a)
    if abc is None:return None
    _,S,z,t,s=abc
    return prefix_general(a,z,t,s)
def screen_impl(a):
    r=prefix(a)
    if r is None:return None
    C,A=r
    dd=lcm(*(x.denominator for x in C),*(x.denominator for row in A for x in row))
    return dd
if __name__=='__main__':
  if len(sys.argv)>1 and sys.argv[1]=='mod':
    for p in critical:
      local=[]
      for aa in [*range(p),p]:
        vv=[Q(aa+p*k) if aa<p else Q(k,p) for k in (1,2,3,5)]
        rr=[screen_impl(v) for v in vv]
        ranks=[None if r is None else int(r%p==0) for r in rr]
        if ranks.count(0):local.append(aa)
        print(p,'projective a',aa,ranks,flush=True)
      print(p,'nonexcluded ordinary sample residues',local,flush=True)
  else:
    H=int(sys.argv[1]) if len(sys.argv)>1 else 22
    all_good=[]
    for a in sorted({Q(a,b) for b in range(1,H+1) for a in range(-H,H+1) if gcd(a,b)==1},
                    key=lambda x:(max(abs(x.numerator),x.denominator),x)):
        d=screen_impl(a)
        if d is None or any(d%p==0 for p in critical):continue
        all_good.append((a,d))
        print(a,'denominator',d,'outside',strip(d),flush=True)
    print('passing all five',len(all_good),'paid directly',sum(strip(d)==1 for _,d in all_good),flush=True)
