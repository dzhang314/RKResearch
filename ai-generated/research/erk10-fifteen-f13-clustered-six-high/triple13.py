#!/usr/bin/env python3
"""Actual exact F13 triple/two-pair search, requiring three distinct ratios at the triple."""
from itertools import product
from collections import Counter
from pathlib import Path
import json
import contacts13 as M
P= M.P; F,p,V,W,I=P.F,P.p,P.V,P.W,P.I
C=Counter()
def fractions(y,rs):
 if len(rs)==1:return [(W[y],)]
 if len(rs)==2:
  a,b=rs;assert a!=b
  w0=-W[y]*b*I(a-b)%p
  return [(w0,(W[y]-w0)%p)]if w0 and w0!=W[y] else []
 assert len(rs)==3
 a,b,c=rs
 assert len({a,b,c})>=2
 return [(u,v,w)for u in range(1,p)for v in range(1,p)
         if (w:=(W[y]-u-v)%p) and (u*a+v*b+w*c)%p==0]

def cut(ms,y,rs):
 fr=fractions(y,[r[0]for r in rs])
 if not fr:return 0
 bas=[]
 for _,_,ks in rs:
  for v in ks:
   if v==(0,0):continue
   if not bas:bas=[v]
   elif (bas[0][0]*v[1]-bas[0][1]*v[0])%p:return ms
 scale=I(M.G[y])
 possible=0
 for W0 in fr:
  a,b=(sum(w*r[1][k]for w,r in zip(W0,rs))*scale%p for k in (0,1))
  if not bas:possible|=1<<M.point(a,b)
  else:
   u,v=bas[0]
   for j in range(p):possible|=1<<M.point(a+j*u,b+j*v)
 return ms&possible

def run(duplicate_shapes=False):
 C.clear()
 for ys,qs,*PP in P.open_available():
  C['three active initial sites']+=1
  for triple in sorted(set(ys[1:])):
   active=set(ys[1:])
   rem={y:(3 if y==triple and not duplicate_shapes else 2 if y in active else 1)-ys.count(y)for y in V}
   d={y:[]for y in V}
   for i in range(1,len(ys)):d[ys[i]].append(M.solve_prefix(ys[:i+1],qs[:i+1],PP))
   def rec(inputs,depth,possible):
    C[depth]+=1
    if depth==(6 if duplicate_shapes else 10):
     raise AssertionError(("unexpected prefix",ys[:],qs[:]))
    for y in rem:
     if not rem[y]:continue
     rb=P.rhs(y,0,*PP)
     A=list(map(list,zip(*inputs)))
     if y not in active:options=[0]if P.affine(A,rb,depth)is not None else []
     else:
      ra=P.rhs(y,1,*PP)
      options=P.get_options([r+[v-u]for r,u,v in zip(A,ra,rb)],rb,depth+1)
     for q in options:
      if y in active and ((y!=triple and not q)or any(r==q and z==y for z,r in zip(ys,qs))):continue
      ys.append(y);qs.append(q);rem[y]-=1
      d[y].append(M.solve_prefix(ys,qs,PP))
      v=possible if (duplicate_shapes or rem[y]) else cut(possible,y,d[y])
      if v and rec(inputs+[P.model(y,q)],depth+1,v):return True
      d[y].pop();ys.pop();qs.pop();rem[y]+=1
   if rec([P.model(y,q)for y,q in zip(ys,qs)],4,M.all_codes()):
    print(dict(C),flush=True);return
 print("equal-ratio erasure",duplicate_shapes,dict(C),flush=True)
if __name__=='__main__':
 run(True)
 run(False)
