"""Independent factorial-normalized leaf-insertion replay at the certified dyadic center."""
from circuit import circuit
from extend import route
from math import prod
from functools import cache
from pathlib import Path
import json,mpmath as mp
@cache
def grow(t):
 q={tuple(sorted((*t,())))}
 for i,c in enumerate(t):q|={tuple(sorted((*t[:i],y,*t[i+1:])))for y in grow(c)}
 return q
@cache
def size(t):return 1+sum(size(c)for c in t)
@cache
def gamma(t):return size(t)*prod(gamma(c)for c in t)
def replay():
 mp.mp.dps=145;Q=lambda n,d=1:mp.mpf(n)/d
 z=json.loads(Path(__file__).with_name('root.json').read_text());x=[Q(t,2**z['bits'])for t in z['center']]
 _,data=circuit(x,Q,True);A,b,th,*_=data;A15,B15,A16,B16=route(A,b,th,Q)
 layer={()};J={};maximum=[Q(0)]*6;passed=[0]*6;sizecounts=[];signs={}
 for n in range(1,11):
  sizecounts.append(len(layer))
  for t in layer:
   v=[prod((J[c][i]for c in t),start=Q(1))for i in range(16)]
   for j,(w,k,maxn)in enumerate(zip(b[:3]+B15+[B16],[1,2,3,1,2,1],[8,8,8,9,9,10])):
    if n>maxn:continue
    p=gamma(t)*prod(range(n+1,n+k+1))*sum((a*x for a,x in zip(w,v)),Q(0))-1
    maximum[j]=max(maximum[j],abs(p));passed[j]+=1
   if n<10:J[t]=[sum((x*y for x,y in zip(row,v)),Q(0))for row in A16]
  layer=set().union(*(grow(t)for t in layer))
 print('all leaf-grown counts',sizecounts,'actual target counts',passed,'factorial normalized relative residual',list(map(lambda x:mp.nstr(x,5),maximum)))
 assert sizecounts==[1,1,2,4,9,20,48,115,286,719] and passed==[200]*3+[486]*2+[1205] and max(maximum)<Q(1,10**110)
if __name__=='__main__':replay()
