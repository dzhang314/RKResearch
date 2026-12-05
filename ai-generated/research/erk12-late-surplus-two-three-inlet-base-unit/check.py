#!/usr/bin/env python3
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import lcm
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import flint
base=Path(__file__).resolve().parent.parent;pp=base/'erk12-late-surplus-two-three-marker-pencil-boundary'/'check.py'
ss=spec_from_file_location('marker',pp);mo=module_from_spec(ss);ss.loader.exec_module(mo);cover=mo.cover
p=65537;P=cover.P;C=flint.fmpq_mpoly_ctx.get(('z','r','t','x'),'lex');z,r,t,x=C.gens();hh=lambda a,b:flint.fmpq(a,b)
def convert(q):
 a=q.to_dict();d=lcm(*(int(v.q) for v in a.values()));assert d%p!=0
 return {tuple(map(int,k[:3])):int((v*d).p) for k,v in a.items()}
def slopes(poly,j,sgn):
 # Every vertex of the relevant lower Newton polygon is a p-unit coefficient.
 values={}
 for k,v in poly.items():
  u=k[j];cost=sgn*k[0]
  if u not in values or cost<values[u][0]:values[u]=(cost,v)
 low=[]
 for u in sorted(values):
  while len(low)>=2:
   a,b=low[-2:]
   if (values[b][0]-values[a][0])*(u-b)>=(values[u][0]-values[b][0])*(b-a):low.pop()
   else:break
  low.append(u)
 assert all(values[u][1]%p for u in low)
 return sorted(F(values[a][0]-values[b][0],b-a) for a,b in zip(low,low[1:]))
def face(poly,wt):
 dd=lcm(*(n.denominator for n in wt));w=[int(dd*v) for v in wt];cost=lambda k:sum(kv*wv for kv,wv in zip(k,w));lo=min(cost(k) for k in poly);d={}
 for k,n in poly.items():
  if cost(k)==lo:d[k[1:]]=(d.get(k[1:],0)+n)%p
 d={k:v for k,v in d.items() if v}
 if not d:return {}
 # All leading residues of the shifted r and of t are nonzero in the torus.
 a=min(i for i,j in d);b=min(j for i,j in d);return {(i-a,j-b):n for (i,j),n in d.items()}
def torus(fs):
 # Pure r and t edge equations guarantee finite possibilities in each coordinate.
 polys=[]
 for d in fs:
  if not d:continue
  if all(j==0 for i,j in d):
   lo=max(i for i,j in d);polys.append(P([d.get((k,0),0) for k in range(lo+1)]))
 roots=reduce(lambda a,b:a.gcd(b),polys);assert roots and roots[0]!=0
 roots=roots//roots.gcd(roots.derivative());out=[]
 for h,e in roots.factor()[1]:
  K=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)(list(map(int,h))),fq_type='FQ_NMOD');q=K.gen();R=flint.fq_default_poly_ctx(K);g=R([])
  for d in fs:
   a={}
   for (i,j),n in d.items():a[j]=a.get(j,K.zero())+K(n)*q**i
   if a:g=g.gcd(R([a.get(j,K.zero()) for j in range(max(a)+1)]))
  assert g and g[0]!=K.zero()
  if g.degree()>0:out.append((tuple(map(int,h)),g.degree()))
 return sorted(out)
def solve(ds,sgn,sh,lo,tset,want):
 polys=[convert(q.compose(z,r+sh,t,x)) for q in ds];M,N=polys[:2];rs=slopes(M,1,sgn);ts=slopes(N,2,sgn)
 if sh:
  a={i:v for (i,j,k),v in M.items() if not j and not k};assert a
  end=max(a) if sgn<0 else min(a);assert a[end]%p!=0
  print('exact centre test: nonzero univariate extremal power',end,'unit residue',a[end]%p)
 cand=[]
 for rv,tv in product(rs,ts):
  if (lo is not None and rv<=lo) or (tset is not None and tv not in tset):continue
  fs=[face(q,(F(sgn),rv,tv)) for q in polys];rt=torus(fs)
  for hr,deg in rt:
   assert len(hr)==2 and hr[1]==1;cand.append((rv,tv,(-hr[0])%p,deg))
 assert sorted(cand)==sorted(want),(sh,cand,want)
 print('sign',sgn,'centre',str(sh),'surviving (v(r-centre),v(t),leading r residue,t degree)',[(str(a),str(b),cc,d) for a,b,cc,d in sorted(cand)])
def main():
 M,N=cover.d['M'],cover.T;ds=[C.from_dict(v.to_dict()) for v in [M,N,cover.d['fr'],cover.d['R3'],mo.ch.pencil(),mo.make()]]
 u=lambda a,b:a*pow(b,-1,p)%p
 solve(ds,-1,0,None,None,[(-1,1,u(3,2),5)])
 solve(ds,-1,hh(3,2)*z,-1,[1],[(0,1,u(-1,2),5)])
 solve(ds,-1,hh(3,2)*z-hh(1,2),0,[1],[])
 solve(ds,1,0,None,None,[(0,F(-3,5),u(5,2),25),(0,F(-1,2),u(5,2),12),(1,-1,2,6)])
 solve(ds,1,hh(5,2),0,[F(-3,5),F(-1,2)],[(1,F(-1,2),u(-29,32),4)])
 solve(ds,1,hh(5,2)-hh(29,32)*z,1,[F(-1,2)],[])
 solve(ds,1,2*z,1,[-1],[])
 print('neither valuation sign survives; z and its reciprocal are integral at every place above 65537; fourteen possible nonzero finite base residues')
if __name__=='__main__':main()
