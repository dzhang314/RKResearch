"""Independent physical source inputs, disjoint bounded CRTs and an unrelated full gamma-section interpolation."""
from sources import D,R,X,ZZ,Z,F,MM,SourceFileLoader,digest
from flint import fmpz_mod_mpoly_ctx as MD
from sympy import nextprime
from math import prod
from pathlib import Path
import json,sys
du=SourceFileLoader('mainQLiteralSmall',str(R/'sdirk-eight-depth-nine-quartic-rank-small-curve-impossible/direct.py')).load_module()
def full(E,S,data):
 A=ZZ.get(('g','s'));W=[]
 for e,row in zip(E[:2],data):
  cap,dv=map(int,row['cap']);m,n=5,18;N=(cap+1)*(dv+1);H=1;cf=[0]*N;p=2**30+1000;count=0;bound=row['bound']
  assert bound==m*sum(abs(int(t))for t in S.to_dict().values()).bit_length()+n*sum(abs(int(t))for t in e.to_dict().values()).bit_length()
  while H<=2**(bound+1):
   p=int(nextprime(p));K=MD.get(('g','s','r'),p)
   ev=lambda h:K.from_dict({k:int(v)%p for k,v in h.to_dict().items()});f,q=ev(e),ev(S);assert f.degrees()[2]==m and q.degrees()[2]==n;r=f.resultant(q,2);h=r.to_dict();iv=pow(H,-1,p)
   for i in range(cap+1):
    for j in range(dv+1):
     a=i*(dv+1)+j;cf[a]+=H*((int(h.get((i,j,0),0))-cf[a])*iv%p)
   H*=p;count+=1
  z=A.from_dict({(i//(dv+1),i%(dv+1)):a-H if 2*a>H else a for i,a in enumerate(cf)if a});w=du.pos(z);assert w.degrees()==(cap,dv) and digest(w)==row['sha'] and w*int(row['content'])==z
  print('distinct original interval of primes',count,H.bit_length(),'centered CRT agrees coefficientwise via primitive digest',row['sha'],flush=True);W.append(w)
 return W
def sections(E,S,W,data):
 p=2003;K=MM.get(('s','r'),p)
 def grid(f):
  d=f.to_dict();n=int(f.degrees()[0]);return {t:F([int(d.get((i,*t),0))for i in range(n+1)],p)for t in {tuple(map(int,k[1:]))for k in d}}
 tables=list(map(grid,[*E[:2],S,*W]));seen=0;g=1
 while seen<319:
  g+=1;ss=[K.from_dict({t:int(z(g))for t,z in a.items()})for a in tables[:3]]
  if [w.degrees()[1]for w in ss]!=[5,5,18]:continue
  for f,w,h in zip(ss[:2],tables[3:],data):
   z=f.resultant(ss[2],1);d=z.to_dict();ct=int(h['content'])%p;assert all(int(d.get((j,0),0))==int(v(g))*ct%p for(j,),v in w.items())
   assert z.degrees()[0]<=int(h['cap'][1])and set(d).issubset({(j,0)for j, in w})
  seen+=1
 print('319 full distinct gamma sections reproduce both entire fixed pi-resultants modulo unrelated 2003, independently of three-variable elimination',flush=True)
def source(data):
 E,S=du.qinputs();z=du.du.slices(E[0],E[1]);M=du.pos(next(f for f,m in z.factor()[1]if f.degrees()==(52,28)));W=full(E,S,data);sections(E,S,W,data);return E,S,M,W
