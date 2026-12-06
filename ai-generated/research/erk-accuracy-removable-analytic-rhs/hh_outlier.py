#!/usr/bin/env python3
"""Identify and replay largest q113 matched endpoint arithmetic ratio."""
from pathlib import Path
import argparse,json
import analytic_program as AP
import analytic_run as AR
import hh_model as HH
from analytic_program import Q,G
def run(root):
 m=HH.model();P=HH.Program(m);L=HH.Program(m,'literal');y=tuple(map(Q,m['states'][0]));H=Q(m['h'])
 T={v['id']:v for v in AP.read(root/'erk-accuracy-memory-electrodiffusion-holdout'/'format-tables.json.gz')};rows=[]
 with G.context(precision=320):
  for n,z in T.items():
   a=AR.qt(z['rounded']['113']);st=AR.stepper(P,a,113);li=AR.stepper(L,a,113);hi=AR.stepper(P,a,320)
   for div in (1,2):
    h=H/div;ns=8*div;co,b=AR.traj(hi,y,h,ns);u,b1=AR.traj(st,y,h,ns);v,b2=AR.traj(li,y,h,ns);assert not(b or b1 or b2)
    x,z2=AR.err(u,co),AR.err(v,co);rows.append((z2/x,n,div,x,z2))
  w=max(rows);a=AR.qt(T[w[1]]['rounded']['113']);orig=HH.reciprocal_exprel;calls=[]
  def logged(x,mode='stable'):
   z=orig(x,mode)
   if mode=='literal' and x:
    c=orig(x,'stable');calls.append((float(abs((z-c)/c)),str(Q(x)),str(Q(z)),str(Q(c))))
   return z
  try:
   HH.reciprocal_exprel=logged;AR.traj(AR.stepper(L,a,113),y,H/w[2],8*w[2])
  finally:HH.reciprocal_exprel=orig
  return dict(outlier=w,maxSameArgumentPrimitiveDifference=max(calls),minNonzeroArgument=str(min(abs(Q(v[1]))for v in calls)),calls=len(calls))
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--write',action='store_true');o=a.parse_args();z=run(o.source.resolve())
 print(json.dumps(z,separators=(',',':')))
 if o.write:AP.dump(Path(__file__).resolve().parent/'outlier.json',z)
