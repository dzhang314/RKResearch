#!/usr/bin/env python3
"""Paid six-site finite prefix/grade-five cofactor census with live split scores."""
import sys
from collections import Counter
import profiles13 as P
F,p,V,W,I=P.F,P.p,P.V,P.W,P.I
C=Counter()
def point(x,y):return (x%p)*p+y%p
def all_codes():return (1<<(p*p))-1
def col0(ys):return [pow(y,4,p)for y in ys]
def col1(ys,qs):return [y*y*q%p for y,q in zip(ys,qs)]
def gamma(y):
 r=(1-y)%p
 for z in V:
  if z!=y:r=r*(y-z)%p
 assert r
 return I(r)
G={y:gamma(y)for y in V}
def cut(ms,y,rs,dorm=False):
 assert len(rs) in (1,2)
 frac=[]
 if len(rs)==1:frac=[(W[y],)]
 elif dorm:frac=[(h,(W[y]-h)%p)for h in range(1,p)if h!=W[y]]
 else:
  a,b=[r[0]for r in rs]
  assert a and b and a!=b
  w0=-W[y]*b*I(a-b)%p
  frac=[(w0,(W[y]-w0)%p)]
 bas=[]
 for _,_,ks in rs:
  for v in ks:
   if v==(0,0):continue
   if not bas:bas=[v]
   elif (bas[0][0]*v[1]-bas[0][1]*v[0])%p:return ms
 scale=I(G[y])
 possible=0
 for W0 in frac:
  a,b=(sum(w*r[1][k]for w,r in zip(W0,rs))*scale%p for k in (0,1))
  if not bas:possible|=1<<point(a,b)
  else:
   u,v=bas[0]
   for j in range(p):possible|=1<<point(a+j*u,b+j*v)
 return ms&possible

def solve_prefix(ys,qs,PP):
 idx=len(ys)-1
 M=[P.model(y,q)for y,q in zip(ys[:-1],qs[:-1])]
 A=list(zip(*M)) if M else [[]]*6
 r=P.affine(A,P.rhs(ys[-1],qs[-1],*PP),idx)
 assert r is not None
 vv=[col0(ys[:-1]),col1(ys[:-1],qs[:-1])]
 b=( (F.dot(r[0],vv[0])-I(5)*pow(ys[-1],5,p))%p, F.dot(r[0],vv[1]))
 K=[tuple(F.dot(u,v)for v in vv)for u in r[1]]
 return qs[-1],b,K

def run(dormant=False,local_only=False):
 C=Counter(); survivor=None
 for ys,qs,*PP in P.open_available():
  C['three active initial sites']+=1
  for solo in sorted(set(V)-set(ys)):
   rem={y:(1 if y==solo else 2)-ys.count(y)for y in V}
   dorm=next(iter(set(V)-set(ys)-{solo})) if dormant else -1
   d={y:[]for y in V}
   for i in range(1,len(ys)):
    d[ys[i]].append(solve_prefix(ys[:i+1],qs[:i+1],PP))
   def rec(M,depth,possible):
    C[depth]+=1
    if depth==(6 if local_only else 10):
     nonlocal survivor
     survivor=(ys[:],qs[:],solo,dorm,possible)
     return True
    for y in rem:
     if not rem[y]:continue
     rb=P.rhs(y,0,*PP)
     A=list(map(list,zip(*M)))
     if y in (solo,dorm):
      options=[0]if P.affine(A,rb,depth)is not None else []
     else:
      ra=P.rhs(y,1,*PP)
      options=P.get_options([r+[v-u]for r,u,v in zip(A,ra,rb)],rb,depth+1)
     for q in options:
      if y not in (solo,dorm) and (not q or any(r==q and u==y for u,r in zip(ys,qs))):continue
      ys.append(y);qs.append(q);rem[y]-=1
      d[y].append(solve_prefix(ys,qs,PP))
      v=possible if (local_only or rem[y]) else cut(possible,y,d[y],y==dorm)
      if v and rec(M+[P.model(y,q)],depth+1,v):return True
      d[y].pop();ys.pop();qs.pop();rem[y]+=1
   if rec([P.model(y,q)for y,q in zip(ys,qs)],4,all_codes()):break
  if survivor:break
 print('dormant pair',dormant,'local only',local_only,'census',dict(C),'survivor',survivor,flush=True)
 return survivor
if __name__=='__main__':
 assert run(True,True) is None
 assert run(False) is None
