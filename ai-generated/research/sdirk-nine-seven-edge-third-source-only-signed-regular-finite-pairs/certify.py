"""Global guarded syzygy saturation of the two-independent-second-clock tensor."""
from pathlib import Path
import sys,types
pre=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs';sys.path.insert(0,str(pre))
from wide import *
from math import prod
from itertools import combinations
def saturated():
 F,Q,g=rows();ag=fetch('free_aggregate_transport',R/'sdirk-nine-seven-edge-third-joint-second-clock-cover/aggregate.py')
 agg=types.FunctionType(ag.samples.__code__,dict(ag.samples.__globals__,hull=lambda *_:(None,g)))
 Q.append(flat(agg(q,u,y,Bi,Bi.inverse)))
 H=[u,2-u,x,c];idx=[0,1,2,4]
 den=[prod([h-z for j,z in enumerate(H)if j!=i],start=Bi(1))for i,h in enumerate(H)]
 nu=prod(den,start=Bi(1));row=[nu*z for z in F[3]]
 for i,z in enumerate(H):
  gamma=z-c if i<3 else -(c-u)*(c-(2-u))*(c-x)
  v=gamma*nu.exact(den[i])*prod([y-h for j,h in enumerate(H)if j!=i],start=Bi(1))
  row=[a-v*b for a,b in zip(row,F[idx[i]])]
 inc=prod([y-h for h in H],start=Bi(1));F[3]=[f.exact(inc)for f in row]
 deg=lambda row:max(f.deg(1)+j%2 for j,f in enumerate(row))
 d0=list(map(deg,F));assert d0==[2,2,2,3,2,2]
 p,qc,u0=65537,3669,4081;pls=[(p,qc,u0),(786433,744278,156437)];red=reducer(pls)
 a=[f.top(3-j%2)for j,f in enumerate(F[3])];b=[f.top(2-j%2)for j,f in enumerate(F[5])]
 j=next(j for j in range(24)if a[j].d and b[j].d and all(int(v[0])for v in red(a[j])+red(b[j])))
 assert all(a[j]*w==b[j]*v for v,w in zip(a,b))
 F[3]=[b[j]*f-y*a[j]*g for f,g in zip(F[3],F[5])]
 ds=list(map(deg,F));qs=list(map(deg,Q));assert ds==[2]*6 and qs==[2,2,2,8,1,2]
 print('original K[x,y] saturated row and top proportionality: four exact incidences, 24 exact cross-products; top coordinate',j,'scales at both vertical places',[(int(v[0]),int(w[0]),int(t[0]))for v,w,t in zip(red(nu),red(a[j]),red(b[j]))]);print('final tau-weighted y-degrees: six cubics and six quartic rows',ds,qs)
 print('full nonzero generated saturated bivariate coefficient count/hash',*hashpolys(f for A in (F,Q)for r in A for f in r))
 return F,Q,pls
if __name__=='__main__':saturated()
