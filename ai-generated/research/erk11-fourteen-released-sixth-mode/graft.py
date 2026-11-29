"""Independent rooted leaf-growth and unnormalized B-series replay of the literal."""
from field import N,K,Q
from math import prod
from functools import cache
from pathlib import Path
import json
@cache
def grow(t):
 z={tuple(sorted((*t,())))}
 for i,c in enumerate(t):
  z|={tuple(sorted((*t[:i],s,*t[i+1:])))for s in grow(c)}
 return z
@cache
def size(t):return 1+sum(size(c)for c in t)
@cache
def gamma(t):return size(t)*prod(gamma(c)for c in t)
def dec(u):return N(*(K(*m)for m in u))
def dot(a,b):return sum((x*y for x,y in zip(a,b) if x and y),N(0))
z=json.loads(Path(__file__).with_name('literal.json').read_text())
A=[[dec(y)for y in r]for r in z['A']];B=[[dec(y)for y in r]for r in z['b']]
assert [len(r)for r in A]==list(range(14)) and len(B)==3
layer={()};primitive={};rates=[[0]*8 for _ in B];groups=[]
for k in range(1,9):
 groups.append(len(layer))
 for t in layer:
  v=[prod((primitive[ch][i]for ch in t),start=N(1))for i in range(14)]
  for shift,b in enumerate(B,1):
   passed=gamma(t)*prod(range(k+1,k+shift+1))*dot(b,v)==1
   flat=all(size(c)<=5 for c in t)
   assert passed or (k==8 and not flat)
   rates[shift-1][k-1]+=int(passed)
  if k<8:primitive[t]=[dot(a,v)for a in A]
 layer=set().union(*(grow(t)for t in layer))
assert groups==[1,1,2,4,9,20,48,115]
assert all(rr[:-1]==groups[:-1] for rr in rates)
assert [sum(r)for r in rates]==[180,152,132]
print('independent physical leaf-growth coverage:',groups,'actual paid generational counts:',rates)
