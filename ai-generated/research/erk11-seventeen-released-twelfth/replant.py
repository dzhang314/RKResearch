"""Advance a concrete ordered-field candidate past the first forced row change."""
from pathlib import Path
import sys,os
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent/'erk11-seventeen-fixed-ancestry'))
from exact import *
def echelon(rows):
 bb={};inds=[]
 for i,row in enumerate(rows):
  v=row.copy()
  for h,b in sorted(bb.items()):
   if v[h]!=Z:
    e=neg(v[h]);v=[add(x,mul(e,y))for x,y in zip(v,b)]
  h=next((h for h,x in enumerate(v)if x!=Z),None)
  if h is not None:
   e=inv(v[h]);bb[h]=[mul(e,x)for x in v];inds.append(i)
 return bb,inds
def solve(M,t):
 m=len(M[0]);q=len(t[0]);bb,_=echelon([row+v for row,v in zip(M,t)]);assert all(h<m for h in bb),'inconsistent'
 out=[[Z for _ in range(m)]for q in range(q)]
 for h,p in sorted(bb.items(),reverse=True):
  for d,y in enumerate(out):y[h]=add(p[m+d],neg(dot(p[h+1:m],y[h+1:])))
 return out
def rows(v,q):
 m=next(i for i,n in enumerate(ns)if n>q)if q<9 else len(ns)
 return v[:m]
def decoder(v,q):
 r=rows(v,q);return solve(r,[[rat(int(n==d))for d in range(1,q+1)]for n in ns[:len(r)]])
def rw(v,q,k):
 r=rows(v,q);return solve(r,[[rat(factorial(n-1),factorial(n+k))]for n in ns[:len(r)]])[0]
def integrate(P,y):
 return [dot([rat(y.numerator**(d+1),y.denominator**(d+1)*(d+1))for d in range(len(P))],col)for col in zip(*P)]
def append(v,row):
 E=[];V=[]
 for t,n,raw in zip(T,ns,v):
  a=O
  for j in t:a=mul(a,E[j])
  V.append(raw+[a]);E.append(mul(rat(n),dot(row,raw)))
 return V
def aliases(v,q):
 M=rows(v,q);j=len(M[0]);bb,idx=echelon([row+[rat(int(n==d))for d in range(1,q+1)]for n,row in zip(ns,M)])
 return [r[j:]for h,r in sorted(bb.items())if h>=j]
def main(y=F(1,2)):
 v=[col[:11]for col in Fh];p5=decoder(v,5);a12=integrate(p5,y);v=append(v,a12);p6=decoder(v,6);b5=rw(v,6,5);print('stage 12',str(y),'verified scalar weight at 12',b5[-1],flush=True);aa=aliases(v,7)
 print('new head aliases through seven: dim',len(aa),flush=True)
 return a12,aa,p5,p6,b5
if __name__=='__main__':
 a12,aa,p5,p6,b5=main(F(os.environ.get('CLOCK','1/2')))
 import mpmath as mp
 mp.mp.dps=100;r=mp.sqrt(3);s=mp.sqrt(7);t=mp.sqrt(147+42*s);h=[1,r,s,r*s,t,t*r,t*s,t*r*s];num=lambda val:sum(u*v for u,v in zip(val[0],h))/val[1]
 for v in aa:print('alias',[(d,float(num(e)))for d,e in enumerate(v) if e!=Z],'ell4',float(num(dot(v,[rat(factorial(i),factorial(i+5))for i in range(7)]))),flush=True)
