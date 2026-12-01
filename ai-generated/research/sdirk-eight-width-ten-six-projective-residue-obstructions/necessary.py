"""Integral rank-safe true-fourth obstructions. Build independently from compact or literal scalar inputs."""
from pathlib import Path
from itertools import combinations,permutations
from math import prod
import sys
HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'sdirk-eight-width-ten-no-small-degree-eight-diagonal'
sys.path.insert(0,str(OLD))
from inputs import make,so,q,ZZ,C,g,u,v,local,swap,sym,reduce
def prim(z,hs):
 assert not z.is_zero()
 for h in hs:
  while 1:
   a,r=divmod(z,h)
   if not r.is_zero():break
   z=a
 return so.pos(z)
def data(literal):
 if not literal:
  js,R=q.m.core(g,u,v);_,co,_=q.cical(g,u,v)
  # Compute reversed local in original variables by swapping the polynomial.
  A,B=local(g,u)
  return js,R,(co[1],co[2]),q.cq(g,u,False)[:2],q.cq(g,v,True)[:2],A,B
 import literal as lr
 ld=lr.lf.ld;rd=ld.tree;cache={}
 def tree(t,z):
  if z not in cache:cache[z]=rd.__wrapped__(t,z)
  return cache[z]
 try:
  ld.tree=tree;ds=[ld.coefficients(g,u,v,a,d)for a,d in [(0,0),(1,0),(0,1),(1,1)]]
 finally:ld.tree=rd
 R=[[a,b-a,c-a,d-b-c+a]for a,b,c,d in zip(*ds)]
 js=[(-1)**j*ld.det([r[:j]+r[j+1:]for r in R])for j in range(4)]
 pf,df=lr.fit(g,u,False);pr,dr=lr.fit(g,v,True);A,B=lr.actual_local()
 return js,R,(lr.det(pr,df,dr),lr.det(pr,pf,dr)),(pf,df),(pr,dr),A,B
def guard(s):
 b=1+2*s-s*s;return [s,s-1,s-2,b,4*s-b*(2-s),4*s**3-12*s*s+3*s+2]
def quotient(z,d):
 f,r=divmod(z,d);assert r.is_zero();return f
def res(a,b):
 # Exact polynomial identity for the homogeneous (2,3) Sylvester resultant.
 x,y,z=a;d,e,f,h=b;A=e*z*z-x*z*h-y*z*f+y*y*h;B=d*z*z-x*z*f+x*y*h
 return quotient(z*B**2-y*B*A+x*A**2,z*z)
def sylvester(a,b):
 r=[[0]*i+a+[0]*(2-i)for i in range(3)]+[[0]*i+b+[0]*(1-i)for i in range(2)]
 return sum((-1)**sum(s[i]>s[j] for i in range(5) for j in range(i+1,5))*prod(r[i][j]for i,j in enumerate(s))for s in permutations(range(5)))
def alltests(literal=False):
 js,R,co,pf,pr,A,B=data(literal);hs=[g,*guard(u),*guard(v)]
 def unit(d):
  assert prim(d,hs).is_constant();return d
 def content(w):return reduce(lambda a,b:a.gcd(b),w)
 def sympair(t):
  t=prim(t,hs);return [sym(prim(z,hs))if not z.is_zero()else so.S.T.constant(0) for z in(t+swap(t),quotient(t-swap(t),u-v))]
 R=[[x//unit(content(row))for x in row]for row in R]
 # Both surviving cofactors are nonzero at every physical original point by even rank three.
 div=content(co);co=[x//div for x in co];K=[a*co[0]+b*co[1]for a,b in zip(A,B)]
 wj=[]
 for i,j in combinations(range(3),2):
  a,b=R[i],R[j]
  L=[a[0]*b[2]-a[2]*b[0],g*(a[1]*b[2]+a[0]*b[3]-a[3]*b[0]-a[2]*b[1]),g*g*(a[1]*b[3]-a[3]*b[1])]
  h=content(L);h=h//prim(h,hs);L=[x//h for x in L]
  wj.append(sympair((sylvester if literal else res)(L,K)))
 out=[sum(v[j]*m for v,m in zip(wj,(1,2,4)))for j in (1,0)]
 print('clock-row-pairs integer even/odd tensors',*[so.digest(z)for pair in wj for z in pair],flush=True)
 js=[x//unit(content(js))for x in js]
 def row(pc,ar,br):
  pf,df=pc
  m=[[p*br[k]+d*ar[k]for k in range(4)]for p,d in zip(pf,df)];h=unit(content(sum(m,[])))
  return [[x//h for x in a]for a in m]
 ff=row(pf,A,B);rr=row(pr,[swap(x)for x in A],[swap(x)for x in B])
 def at(i,j):
  t=min(i,j);return g**(6-i-j)*js[0]**(3-max(i,j))*js[1]**(i-t)*js[2]**(j-t)*js[3]**t
 pairs={(i,j):at(i,j)for i in range(4)for j in range(4)};wq=[]
 for a,b in combinations(range(3),2):
  wq.append(sympair(sum((ff[a][i]*rr[b][j]-ff[b][i]*rr[a][j])*v0 for(i,j),v0 in pairs.items())))
 assert wq[-1][1].is_zero();out+= [sum(v[j]*m for v,m in zip(wq,(1,2,4)))for j in(1,0)]
 print('even-fit-pairs integer even/odd tensors',*[so.digest(z)for pair in wq for z in pair],flush=True)
 assert [z.degrees()for z in out]==[(68,39,36),(68,40,37),(79,43,43),(79,44,43)]
 return out,wj,wq
