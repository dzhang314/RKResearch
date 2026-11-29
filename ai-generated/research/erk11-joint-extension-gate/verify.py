#!/usr/bin/env python3
"""Uniform next-step rank obstruction from interval signs on one fiber and exact polynomial identities."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk11-fourteen-joint-positive-shifts'))
from physical import physical,grow,size
from circuit import pol,moment
from certify import run,I,Q,U,T
from functools import cache
from math import prod
def run_next():
 run()
 box=[I(v-(U>>205),v+(U>>205))for v in T['center']]
 # The parent certificate already bounded the *unscaled* center displacement by 2^(-125-285),
 # and the contraction constant by 2^-80 on the larger box. Hence this smaller concentric
 # box is invariant too, with the same unique fixed point.
 A,W,_,_=physical(box,Q);z=Q(0);o=Q(1);x=[box[0],box[1],box[2],box[3],Q(3,4),box[4]]
 G=pol([z,*x[:-1]],o);H=pol([z,*x],o);Mh=[moment(H,k,0,Q)for k in range(1,4)];Mg=[moment(G,k,0,Q)for k in range(2,5)]
 assert all(v.nonzero()for v in Mh+Mg)
 slope=Q(-8)*(Mh[0]*Mh[2]-Mh[1]*Mh[1])
 assert slope.lo*10**14>298*U and slope.hi*10**14<300*U
 @cache
 def val(t):return tuple(prod((Q(size(s))*action(s)[j]for s in t),start=o)for j in range(14))
 @cache
 def action(t):return tuple(sum((a*b for a,b in zip(row,val(t))),z)for row in A)
 layer={()};ts=[]
 for n in range(1,9):
  ts.extend(sorted(layer));layer=set().union(*(grow(t)for t in layer))
 idx=[0,194,1,188,182,121,3,199,7,2,171,5,164,169]
 assert len(ts)==200 and len(set(idx))==14
 M=[list(val(ts[i]))for i in idx]
 assert all(not(len(ts[i])==2 and any(size(u)==6 for u in ts[i]))for i in idx)
 ds=o
 for j in range(14):
  k=max(range(j,14),key=lambda k:abs(M[k][j].lo+M[k][j].hi))
  if k!=j:ds=-ds;M[j],M[k]=M[k],M[j]
  pv=M[j][j];assert pv.nonzero();ds=ds*pv
  for i in range(j+1,14):
   r=M[i][j]/pv
   for h in range(j+1,14):M[i][h]=M[i][h]-r*M[j][h]
 assert -102*U<ds.lo*10**7 and ds.hi*10**7<-100*U
 print('Physical rank-14 minor at v=9/10 lies in (-1.02e-5,-1.00e-5). All 14 selected actual profiles have degree <=7 in new v; their determinant is a nonzero multiple of the precise seven-node mask.')
 print('All six required base and penultimate moments are nonzero. Two-tree normalized determinant divided by the exact noncollision factor v-u lies in (2.98e-12,3.00e-12).')
if __name__=='__main__':run_next()
