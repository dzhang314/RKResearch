#!/usr/bin/env python3
"""Exactly two active labels, one or two high multiplicities, at the F13 six-site mesh."""
from importlib.util import spec_from_file_location,module_from_spec
from itertools import permutations,product
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,sys.argv[1])
import contacts13 as M
P=M.P;F,I,V,W,p=P.F,P.I,P.V,P.W,P.p
C=Counter()
ALL=M.all_codes()

def span2(vec):
 h=None
 for a,b in vec:
  if a or b:
   if h is None:h=(a,b)
   elif (a*h[1]-b*h[0])%p:return 2,None
 return (0,None)if h is None else (1,h)

def yield_aff(sol,inds=None):
 base,ker=sol
 if inds is None:
  rows=ker
  for t in product(range(p),repeat=len(rows)):
   yield tuple((b+sum(c*r[i]for c,r in zip(t,rows)))%p for i,b in enumerate(base))
 else:
  i,j=inds
  d,r=span2((k[i],k[j])for k in ker)
  x,y=base[i],base[j]
  if not d:yield x,y
  elif d==2:yield from product(range(p),repeat=2)
  else:
   a,b=r
   for t in range(p):yield (x+t*a)%p,(y+t*b)%p

def score(y,qr):
 keys=list(zip(*qr))
 s=P.affine([[1]*len(qr),*keys],[W[y],0,0],len(qr))
 if s is None:return []
 return [r for r in yield_aff(s)if all(r)]

def cut(A,y,info):
 W0=score(y,[d[0]for d in info])
 if not W0:return 0
 d,h=span2(k for _,_,K in info for k in K)
 if d==2:return A
 B=0;f=I(M.G[y])
 for ws in W0:
  a,b=(sum(w*r[1][i]for w,r in zip(ws,info))*f%p for i in (0,1))
  if d==0:B|=1<<M.point(a,b)
  else:
   x,y=h
   for j in range(p):B|=1<<M.point(a+j*x,b+j*y)
 return A&B

def specs(a,b,k,slope):
 qa=-a*a*I(2)%p
 db=(a+2*k*(b-a))%p
 if not db:return
 qb=-a*b*b*I(2*db)%p
 h=k*(b-a)%p
 g=(a*(b*b*I(2)+qb)-b**3*I(3))*I(qb)%p
 j=(a*a*(b*b*I(2)+qb)-b**4*I(4))*I(qb)%p
 G={a:2*a*I(3)%p,b:g}
 H={a:0,b:h}
 J={a:a*a*I(2)%p,b:j}
 N={a:0,b:a*h%p}
 d,n=(1,0)if slope==p else (slope,1)
 def rhs(y,q,r):
  return [y,(y*y*I(2)+q)%p,(y**3*I(3)+G.get(y,0)*q)%p,
    (y**4*I(4)+J.get(y,0)*q+d*r)%p,H.get(y,0)*q%p,(N.get(y,0)*q+n*r)%p]
 return qa,qb,rhs

def states(A,idx,y,rhs,af,rf):
 R=rhs(y,0,0)
 if not af and not rf:
  if P.affine(A,R,idx) is not None:yield 0,0
  return
 cs=[rhs(y,1,0)]if af else []
 if rf:cs.append(rhs(y,0,1))
 B=[list(r)+[(v-col[t])%p for col in cs]for t,(r,v)in enumerate(zip(A,R))]
 if af and rf:
  b=P.affine(B,R,idx+2)
  if b is not None:yield from yield_aff(b,(idx,idx+1))
 else:
  for v in P.get_options(B,R,idx+1):yield (v,0)if af else (0,v)

def dotB(v,y,r):
 return (F.dot(v,[pow(z,4,p)for z in y]),F.dot(v,r))

def solve_terminal(y,q,r,rhs):
 raise AssertionError(("unexpected terminal prefix",y,q,r))

def run(aa,bb,dd):
 C.clear()
 for a,b in permutations(V,2):
  GG=set(V)-{a,b}
  for d in sorted(GG) if dd>1 else [-1]:
   nn={z:aa if z==a else bb if z==b else dd if z==d else 1 for z in V}
   assert sum(nn.values())==9
   for k,slope in product(range(p),range(p+1)):
    st=specs(a,b,k,slope)
    if st is None:continue
    qa,qb,rhs=st
    y,q,r=[0,a],[0,qa],[0,0]
    rem=nn.copy();rem[a]-=1
    Q={z:[]for z in V}
    K0=P.affine([[1],[0],[0],[0],[0],[0]],rhs(a,qa,0),1)
    assert K0 is not None
    Q[a].append(((qa,0),((-pow(a,5,p)*I(5))%p,0),[]))
    def rec(U,idx,A,seenB=False):
     C[idx]+=1
     if idx==10:
      if not any(r):return False
      return solve_terminal(y,q,r,rhs)
     legal=list(rem) if seenB else [a,b]
     for z in legal:
      if not rem[z]:continue
      ac=z in (a,b)
      if not seenB and z==b:opts=[(qb,0)]
      elif not seenB and z==a:opts=[(qa,0)]
      else:opts=states(U,idx,z,rhs,ac,(nn[z]>=2 and (not ac or nn[z]>=3)))
      for e,v in opts:
       s=P.affine(U,rhs(z,e,v),idx)
       if s is None:continue
       b0=dotB(s[0],y,r)
       u0=((b0[0]-pow(z,5,p)*I(5))%p,b0[1])
       Z=((e,v),u0,[dotB(u,y,r)for u in s[1]])
       y.append(z);q.append(e);r.append(v);Q[z].append(Z);rem[z]-=1
       A1=A if rem[z] else cut(A,z,Q[z])
       if A1 and rec([list(row)+[e0]for row,e0 in zip(U,P.model(z,e))],idx+1,A1,seenB or z==b):return True
       y.pop();q.pop();r.pop();Q[z].pop();rem[z]+=1
    if rec(list(zip(P.model(0,0),P.model(a,qa))),2,ALL):
     print((aa,bb,dd),dict(C),flush=True);return True
 print((aa,bb,dd),dict(C),flush=True)
if __name__=="__main__":
 for shape in ((3,2,2),(2,3,2),(3,3,1),(4,2,1),(2,4,1)):
  if run(*shape):break
