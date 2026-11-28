#!/usr/bin/env python3
"""Constructive F13 six-site two-active-pair word chart, with literal independent replay."""
from importlib.util import spec_from_file_location,module_from_spec
from itertools import permutations,product
from collections import Counter
from pathlib import Path
import json
import sys
sys.path.insert(0,sys.argv[1])
import contacts13 as M
P=M.P;F,I,V,W,p=P.F,P.I,P.V,P.W,P.p
C=Counter()

def start(a,b,c):
 qa=-a*a*I(2)%p
 da,db=F.solveUni([[a,b],[a*a,b*b]],[c*c*I(2),c**3*I(3)])
 if not all((da,db)):return
 qb=-da*qa*I(db)%p
 h0=-a*(b*b*I(2)+qb)*I(2)*I(qb)%p
 g0= (a*(b*b*I(2)+qb)-b**3*I(3))*I(qb)%p
 j0= (a*a*(b*b*I(2)+qb)-b**4*I(4))*I(qb)%p
 aG={a:2*a*I(3)%p,b:g0}
 aH={a:0,b:h0}
 aJ={a:a*a*I(2)%p,b:j0}
 aN={a:0,b:a*h0%p}
 assert not (da*qa+db*qb)%p
 rc= (da*a*qa+db*b*qb)%p
 assert rc
 jc=(da*a**3+db*b**3-c**4*I(4))%p
 sigma=jc*I(rc)%p
 def rhs(y,q,r):
  return [y,(y*y*I(2)+q)%p,(y**3*I(3)+aG.get(y,0)*q)%p,
    (y**4*I(4)+aJ.get(y,0)*q+sigma*r)%p,aH.get(y,0)*q%p,(aN.get(y,0)*q+r)%p]
 return [0,qa,qb,0],[0,0,0,rc],rhs

def fractions(W0,rs):
 if len(rs)==1:return [(W0,)]
 if len(rs)==2:
  a,b=rs
  if a==b:
   if a:return []
   return [(w,(W0-w)%p)for w in range(1,p)if w!=W0]
  w=-W0*b*I(a-b)%p
  return [(w,(W0-w)%p)]if w and w!=W0 else []
 return [(u,v,w)for u in range(1,p)for v in range(1,p)
   if (w:=(W0-u-v)%p) and sum(a*b for a,b in zip(rs,[u,v,w]))%p==0]

def cut(ms,y,rs):
 fr=fractions(W[y],[r[0]for r in rs])
 if not fr:return 0
 B=[]
 for _,_,ks in rs:
  for k in ks:
   if k==(0,0):continue
   if not B:B=[k]
   elif (B[0][0]*k[1]-B[0][1]*k[0])%p:return ms
 possible=0
 coeff=I(M.G[y])
 for W0 in fr:
  v,z=(sum(w*r[1][h]for w,r in zip(W0,rs))*coeff%p for h in (0,1))
  if not B:possible|=1<<M.point(v,z)
  else:
   a,b=B[0]
   for j in range(p):possible|=1<<M.point(v+j*a,z+j*b)
 return ms&possible

def dotB(v,ys,rs):
 return F.dot(v,[pow(y,4,p)for y in ys]),F.dot(v,rs)

def summary(i,ys,qs,rs,base,ker):
 y=ys[i]
 t,u=dotB(base,ys[:i],rs[:i])
 return (qs[i]+rs[i])%p,((t-y**5*I(5))%p,u),[dotB(v,ys[:i],rs[:i])for v in ker]

def terminal(ys,qs,rs,rhs):
 raise AssertionError(("unexpected full clustered prefix",ys,qs,rs))

def run(dormant_tripled=False):
 C.clear()
 for a,b,c in permutations(V,3):
  st=start(a,b,c)
  if st is None:continue
  C['three ordinary first']+=1
  q,r,rhs=st;y=[0,a,b,c]
  active=[a,b]
  RR=set(V)-{a,b,c}
  for solo in sorted(RR) if not dormant_tripled else [-1]:
   rem={z:(1 if z in (RR if dormant_tripled else {solo}) else 3 if dormant_tripled and z==c else 2)-y.count(z)for z in V}
   assert sum(rem.values())==6
   d={z:[]for z in V}
   for i in range(1,len(y)):
    A=list(zip(*(P.model(z,v)for z,v in zip(y[:i],q[:i]))))
    Z=P.affine(A,rhs(y[i],q[i],r[i]),i)
    assert Z is not None
    d[y[i]].append(summary(i,y,q,r,*Z))
   def rec(A,idx,possible):
    C[idx]+=1
    if idx==10:return terminal(y,q,r,rhs)
    for z in rem:
     if not rem[z]:continue
     ac=z in active
     rb=rhs(z,0,0)
     if z in (RR if dormant_tripled else {solo}):
      vv=[0]if P.affine(A,rb,idx)is not None else []
     else:
      ra=rhs(z,int(ac),int(not ac))
      vv=P.get_options([list(w)+[v-u]for w,u,v in zip(A,ra,rb)],rb,idx+1)
     for s in vv:
      if ac and (not s or any(u==s and w==z for u,w in zip(q,y))):continue
      qq,rr=(s,0)if ac else (0,s)
      Z=P.affine(A,rhs(z,qq,rr),idx)
      assert Z is not None
      y.append(z);q.append(qq);r.append(rr);rem[z]-=1
      d[z].append(summary(idx,y,q,r,*Z))
      pp=possible if rem[z] else cut(possible,z,d[z])
      if pp:
       AA=[list(w)+[v]for w,v in zip(A,P.model(z,qq))]
       if rec(AA,idx+1,pp):return True
      d[z].pop();rem[z]+=1;y.pop();q.pop();r.pop()
   A=list(zip(*(P.model(z,v)for z,v in zip(y,q))))
   if rec(A,len(y),M.all_codes()):print(dict(C),flush=True);return
 print("dormant tripled",dormant_tripled,dict(C),flush=True)

if __name__=="__main__":
 run()
 run(dormant_tripled=True)
