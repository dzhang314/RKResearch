#!/usr/bin/env python3
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
from functools import lru_cache,reduce
from itertools import combinations,permutations
from math import gcd,factorial,lcm,prod
from fractions import Fraction
import io,contextlib,flint
import numpy as np
from scipy.spatial import ConvexHull
@lru_cache(None)
def det(rows):
 if not rows:return 1
 if len(rows)==1:return rows[0][0]
 return sum((-1)**j*v*det(tuple(tuple(r[i] for i in range(len(rows)) if i!=j) for r in rows[1:])) for j,v in enumerate(rows[0]) if v)

def affine_axes(P):
 d=len(P[0]);base=P[0];pivs=[];vec=[]
 for p in P[1:]:
  v=tuple(x-y for x,y in zip(p,base)); k=len(vec)+1
  for ax in combinations(range(d),k):
   if det(tuple(tuple(w[j] for j in ax) for w in [*vec,v])):
    vec.append(v);pivs=ax;break
  if k==d and len(vec)==d:break
 return tuple(pivs)

def oriented_normal(rows):
 d=len(rows);p0=rows[0];vs=[tuple(x-y for x,y in zip(p,p0)) for p in rows[1:]]
 u=[(-1)**j*det(tuple(tuple(v[k] for k in range(d) if k!=j) for v in vs)) for j in range(d)];g=reduce(gcd,map(abs,u))
 if not g:return
 u=tuple(v//g for v in u);c=sum(a*b for a,b in zip(u,p0));return u,c

def dot(p,q):return sum(x*y for x,y in zip(p,q))
@lru_cache(None)
def exactfaces(P):
 # P may contain nonvertices. Project affinely and bijectively onto a subset of axes.
 ax=affine_axes(P);d=len(ax)
 if d==0:return tuple(),tuple(P[:1]),0
 pts=tuple(tuple(a[j] for j in ax) for a in P)
 if d==1:
  vs=tuple(sorted([P[pts.index(min(pts))],P[pts.index(max(pts))]]));return tuple((v,) for v in vs),vs,d
 a=np.array(pts,dtype=np.int64); hu=ConvexHull(a); us=[];hs=set();fv=[]
 for inds in hu.simplices:
  plane=oriented_normal(tuple(pts[int(i)] for i in inds));
  if plane is None:continue
  n,h=plane
  if n[0:1] and next(i for i in n if i)<0:n=tuple(-i for i in n);h=-h
  if (n,h) in hs:continue
  hs.add((n,h));bounds=a@np.array(n,dtype=np.int64)-h
  # Exact fixed int64 throughout: parameters small, also check this actual dot-product bound.
  assert max(abs(v) for v in n)*int(np.max(np.abs(a)))*d+abs(h)<2**62
  assert np.max(bounds)==0 or np.min(bounds)==0
  claims=tuple(P[int(i)] for i in np.flatnonzero(bounds==0));fv.append(claims)
 counts={};vertices=set();real=[]
 for face in fv:
  facets,verts,dim=exactfaces(face);assert dim==d-1
  for ridge in facets: counts[ridge]=counts.get(ridge,0)+1
  vertices.update(verts);real.append(verts)
 # Each true ridge has just two incident facets; the complete facet adjacency graph is connected.
 assert counts and set(counts.values())=={2} and len(real)==len(set(real))
 return tuple(sorted(real)),tuple(sorted(vertices)),d

def fast_hull(points):
 # Determine a candidate vertex hull; prove it equals the full hull, by exact faces plus containment.
 P=tuple(sorted(set(tuple(map(int,a)) for a in points)));ax=affine_axes(P);d=len(ax)
 if d<=1:return exactfaces(P)[1]
 a=np.array([[p[j] for j in ax] for p in P],dtype=np.int64);hp=ConvexHull(a);c=tuple(P[int(i)] for i in sorted(hp.vertices));faces,vs,dim=exactfaces(c);assert dim==d
 for f in faces:
  qs=tuple(tuple(p[j] for j in ax) for p in f);b=qs[0];chosen=[b]
  for p in qs[1:]:
   if len(affine_axes(tuple(chosen+[p])))==len(chosen):chosen.append(p)
   if len(chosen)==d:break
  n,h=oriented_normal(tuple(chosen));assert max(abs(v) for v in n)*int(np.max(np.abs(a)))*d+abs(h)<2**62
  bounds=a@np.array(n,dtype=np.int64)-h;assert np.max(bounds)==0 or np.min(bounds)==0
 return vs
@lru_cache(None)
def triangulate(v):
 c,verts,k=exactfaces(v)
 if k==0:return ((verts[0],),)
 first=min(verts);return tuple((first,)+s for f in c if first not in f for s in triangulate(f))
def vol(V):
 if len(affine_axes(V))<4:return 0
 return sum(abs(det(tuple(tuple(p[i]-s[0][i] for i in range(4)) for p in s[1:]))) for s in triangulate(V))
def mixed(supports):
 zero=((0,0,0,0),);polys={0:zero};total=0;Vs=[fast_hull(S) for S in supports]
 assert list(map(len,Vs))==[16,12,23,58];rows=[]
 for i in range(1,16):
  idx=i.bit_length()-1;ix=i^(1<<idx);q=Vs[idx] if not ix else fast_hull([tuple(x+y for x,y in zip(p1,p2)) for p1 in polys[ix] for p2 in Vs[idx]])
  polys[i]=q;v=vol(q);rows.append(v);total+=(-1)**(4-i.bit_count())*v

 assert rows==[0,0,15150,1966,38028,22424,148300,78004,243780,236268,643226,425570,992592,909764,1935960];assert total%24==0;print('normalized Minkowski volumes',rows)
 return total//24

def inputs():
 p=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-scale-free-charge-shape'/'check.py';ss=spec_from_file_location('shape',p);s=module_from_spec(ss)
 with contextlib.redirect_stdout(io.StringIO()):ss.loader.exec_module(s)
 c=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,r,t,x=c.gens();data=s.mo.original_polynomials();base=[c.from_dict(data[k]) for k in ['A','fr','Zq']]
 a=[c.from_dict({(i,j,4-ll,k):int(n) for (i,j,k),n in f.terms()}) for ll,f in enumerate(s.aa)]
 M=[[Fraction(factorial(i)*factorial(j),factorial(i+j+1)*w) for i in range(2,7)] for j,w in zip(range(2,6),[1,3,8,20])];v=lcm(*(w.denominator for row in M for w in row));m=[[int(v*w) for w in row] for row in M];h=[sum([m[j][i]*w for i,w in enumerate(a)],c.constant(0)) for j in range(4)];Q=[h[0]*h[2]-h[1]**2,h[0]*h[3]-h[1]*h[2],h[1]*h[3]-h[2]**2];H,rem=divmod(-Q[0]+8*Q[1]-88*Q[2],t**2);assert not rem and H.degrees()==(18,10,6,4) and len(H.to_dict())==5352
 v=lambda f:int(f(6,187,1004,230))%1009;assert [v(w) for w in base]==[0,0,0] and v(H)==141
 assert sum(prod(row[k] for row,k in zip([f.degrees() for f in [*base,H]],p)) for p in permutations(range(4)))==7528
 print('four true multidegrees (8,4,0,2), (4,4,5,0), (5,3,5,3), (18,10,6,4); generic residue 141 (mod 1009); multihomogeneous bound 7528')
 return [f.to_dict() for f in [*base,H]]
if __name__=='__main__':
 assert mixed(inputs())==5972;print('certified support vertices 16,12,23,58; exact mixed volume 5972')
