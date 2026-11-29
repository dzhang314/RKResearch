#!/usr/bin/env python3
"""Independent exact grade-by-grade symbolic reduction of every rooted shape, at variable horizon."""
from pathlib import Path
from fractions import Fraction as Q
from functools import cache
from math import prod,factorial
from sympy.polys.fields import field
from sympy import QQ
import json
K,t=field('t',QQ);O=K(1);Z=K(0)
def decode(f):
 def p(a):
  return sum((K(Q(s).numerator)/K(Q(s).denominator)*t**i for i,s in enumerate(a)),Z)
 return p(f[0])/p(f[1])
src=json.loads(Path(__file__).with_name('opening.json').read_text());A=[[decode(f)for f in r]for r in src['A']];Pi=[[decode(f)for f in r]for r in src['Pi']]
@cache
def grow(t):
 h={tuple(sorted((*t,())))}
 for j,u in enumerate(t):h|={tuple(sorted((*t[:j],q,*t[j+1:])))for q in grow(u)}
 return h
@cache
def n(t):return 1+sum(map(n,t))
@cache
def value(t):
 return tuple(prod((n(q)*act(q)[j]for q in t),start=O)for j in range(8))
@cache
def act(t):return tuple(sum((a*b for a,b in zip(r,value(t))if a and b),Z)for r in A)
@cache
def delta(q):
 p=[-sum((a*v for a,v in zip(row,value(q))if a and v),Z)for row in Pi]
 p += [Z]*max(0,n(q)-len(p));p[n(q)-1]+=O;return tuple(p)
def ev(p,x):return sum((v*x**j for j,v in enumerate(p)if v),Z)
v=t*(12*t*t-45*t+40)/(15*(t-2)**2);lam=v**3*(3*v*v-15*v+20)/16
def checkSource(u):
 p=delta(u);assert not p[0]and not ev(p,t)and ev(p,v)==lam*ev(p,K(2))
layer={()};counts={s:0 for s in ['flat','one6','one6+leaf','flat7','one7=unary6']};per_shift=[0]*3
for size in range(1,9):
 for root in layer:
  big=[u for u in root if n(u)>=6];assert len(big)<=1
  if not big:tag='flat'
  else:
   u=big[0];f=delta(u);assert f[0]==0
   if n(u)==6:
    checkSource(u);assert all(n(s)==1 for s in root if s!=u)
    tag='one6'if len(root)==1 else 'one6+leaf';assert len(root)<=2
   else:
    assert n(u)==7 and len(root)==1
    nested=[w for w in u if n(w)>=6]
    if not nested:assert not ev(f,t);tag='flat7'
    else:
     assert len(nested)==len(u)==1;w=nested[0];checkSource(w);d=delta(w)
     J=sum((x*t**(j+1)/(j+1)for j,x in enumerate(d)if x),Z)
     assert ev(f,t)==6*J
     tag='one7=unary6'
  counts[tag]+=1
  for k in range(3):per_shift[k]+=1
 layer=set().union(*(grow(q)for q in layer))
assert per_shift==[200]*3
print('All symbolic leaf-growth payout reductions in Q(t); per shift',per_shift,'by genuine rooted shape',counts)
