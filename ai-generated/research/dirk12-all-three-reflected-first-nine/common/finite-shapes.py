#!/usr/bin/env python3
"""Finite distinct-support test for all scalar/offset reductions of the 11-site chart."""
from itertools import combinations
from collections import Counter
import sys,json

def shapes(p):
  mom=tuple(pow(j+1,-1,p) for j in range(12))
  off=tuple(6*pow((j+2)*(j+3)*(j+4)*(j+5),-1,p)%p for j in range(8))
  recip=[None]+[pow(j,-1,p) for j in range(1,p)]
  def add(f,s):return tuple((u-s*v)%p for u,v in zip((0,)+f,f+(0,),strict=True))
  def M(f,mu,i=0):return sum(a*b for a,b in zip(f,mu[i:]))%p
  def ok(f,mu):
    return all(M(f,mu,i)==0 for i in range(len(mu)+1-len(f)))
  def walk(P,X,pos,mx):
    if len(X)==mx: yield P,X;return
    for j in range(pos,p-(mx-len(X))+1):
      yield from walk(add(P,j),X+(j,),j+1,mx)
  res=[];counts=Counter()
  for nc in range(1,7):
    for B,C in walk((1,),(),1,nc):
      if not ok(B,off):continue
      counts['offset',nc]+=1
      A=tuple(x for x in range(2,p) if x not in C)
      P=add(B,0)
      if 1 not in C:P=add(P,1)
      if nc==6 and 1 not in C:
        q0=M(P,mom);q1=(q0-M(P,mom,1))%p
        assert (q0-2*M(P,mom,1)+M(P,mom,2))%p==0
        assert (q0-3*M(P,mom,1)+3*M(P,mom,2)-M(P,mom,3))%p==0
      else:q0=q1=None
      for nh in range(4):
        if q0 is not None and nh==3 and q1:
          L=q0*recip[q1]%p
          choices=((a,b,h) for a,b in combinations(A,2)
                if (s:=(L-recip[(1-a)%p]-recip[(1-b)%p])%p)
                if (h:=(1-recip[s])%p)>b and h in A)
        elif q0 is not None and nh==3 and q0:continue
        else:choices=combinations(A,nh)
        for H in choices:
          Q=P
          for h in H:Q=add(Q,h)
          if not ok(Q,mom):continue
          counts['both',nc,nh,int(1 in C)]+=1;res.append((C,H))
  return dict((str(k),v) for k,v in counts.items()),res

if __name__=='__main__':
  for a in sys.argv[1:]:
    p=int(a);counts,res=shapes(p)
    print(p,counts,len(res),flush=True)
    if '--json' in []:print(json.dumps(res))
