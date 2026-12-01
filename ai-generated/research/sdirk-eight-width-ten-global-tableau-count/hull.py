"""Small exact three-dimensional integer-polytope validation, with no geometric floating-point premise."""
from itertools import combinations,product
from math import gcd
from functools import reduce
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def cross(a,b):return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]for i in range(3))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def facets(v):
 fs={}
 for a,b,c in combinations(v,3):
  n=cross(sub(b,a),sub(c,a));g=reduce(gcd,n)
  if not g:continue
  n=tuple(x//g for x in n);h=dot(n,a);o=[dot(n,x)-h for x in v]
  if min(o)<0<max(o):continue
  if max(o)>0:n=tuple(-x for x in n);h=-h
  fs[n,h]=tuple(sorted(x for x in v if dot(x,n)==h))
 assert len(fs)>=4;return fs
def ring(v,n):
 i=max(range(3),key=lambda j:abs(n[j]));ids=[j for j in range(3)if j!=i];coords={tuple(x[j]for j in ids):x for x in v};pts=sorted(coords)
 def half(v):
  h=[]
  for a in v:
   while len(h)>1 and orient(h[-2],h[-1],a)<=0:h.pop()
   h.append(a)
  return h[:-1]
 return [coords[x]for x in half(pts)+half(pts[::-1])]
def check(cloud,v):
 pts=set(map(tuple,cloud));vv=list(map(tuple,v));assert len(set(vv))==len(vv)and set(vv)<=pts
 fs=facets(vv);fac=[(n,d,ring(w,n))for (n,d),w in fs.items()]
 assert max(abs(t)for x in pts for t in x)<10**4 and all(all(dot(n,x)<=d for x in pts)for n,d,w in fac)
 ref=vv[0];ans=0;bd=0;cent=tuple(map(sum,zip(*vv)));nv=len(vv)
 for n,d,w in fac:
  assert d*nv>dot(n,cent)
  for j in range(1,len(w)-1):
   a,b,c=w[0],w[j],w[j+1];ca=cross(sub(b,a),sub(c,a));ca=ca if dot(ca,n)>0 else tuple(-x for x in ca);ans+=abs(dot(sub(a,ref),ca));bd+=dot(a,ca)
 assert ans==bd and ans>0;return ans,len(fs)
def propose(points):
 from scipy.spatial import ConvexHull
 import numpy as np
 p=np.array(sorted(points),dtype=np.int64);h=ConvexHull(p);return sorted(tuple(map(int,t))for t in p[h.vertices])
def support(q):
 p={tuple(map(int,k))for k in q.to_dict()};return p|{(i,0,k)for i,j,k in p}
def mixed(z,records=None):
 vs=[];results=[];mi=0;ii=0
 for k in (1,2,3):
  for sub0 in combinations(range(3),k):
   cl=support(z[sub0[0]])if k==1 else{tuple(map(sum,zip(*t)))for t in product(*[vs[j]for j in sub0])};cand=propose(cl)if records is None else records[ii]['v'];v=list(map(tuple,cand));vol,n=check(cl,v)
   if k==1:vs.append(v)
   results.append({'i':list(sub0),'v':list(map(list,v)),'volume6':vol,'faces':n});mi+=(-1)**(3-k)*vol;ii+=1
 assert mi%6==0;return mi//6,results
