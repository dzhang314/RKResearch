"""Independent unordered leaf-insertion census and literal physical recurrence at the dyadic center."""
from functools import cache
from math import prod,factorial
from pathlib import Path
import mpmath as mp,json
from nine import circuit
mp.mp.dps=180
case=json.loads(Path(__file__).with_name('root.json').read_text())
Q=lambda n,d=1:mp.mpf(n)/d
p=[Q(x,2**case['bits'])for x in case['center']]
e,st=circuit(p,Q,True);A,b,th,ss,sites,L,pp,co,pr=st
@cache
def grow(t):
 q={tuple(sorted((*t,())))}
 for i,c in enumerate(t):q|={tuple(sorted((*t[:i],g,*t[i+1:])))for g in grow(c)}
 return q
@cache
def size(t):return 1+sum(size(c)for c in t)
@cache
def fact(t):return size(t)*prod(fact(c)for c in t)
r=[list(row)for row in b[:3]]+[[x-row[-1]*k for x,k in zip(row,th)]for row in b[:4]]
ids=[1,2,3,1,2,3,4];prec=[8,8,8,7,7,7,7];trees={()};J={};maxerr=[Q(0)]*7;counts=[0]*7
for n in range(1,9):
 for t in trees:
  vals=[prod((J[t0][i]for t0 in t),start=Q(1))for i in range(14)]
  for j,(k,q,stop)in enumerate(zip(ids,r,prec)):
   if n>stop:continue
   err=abs(fact(t)*prod(range(n+1,n+k+1))*sum((x*y for x,y in zip(vals,q)),Q(0))-1)
   maxerr[j]=max(maxerr[j],err);counts[j]+=1
  if n<8:J[t]=[sum((x*y for x,y in zip(vals,ai)),Q(0))for ai in A]
 trees=set().union(*(grow(t)for t in trees))
print('leaf-insertion orders',prec,'literal counts',counts,'max factorial-relative residual',[mp.nstr(x,6)for x in maxerr])
assert counts==[200,200,200,85,85,85,85] and max(maxerr)<Q(1,10**135)
