"""Over the ordered-donor number field, construct original six true rows; fourth=fifth is never identified as a single physical stage."""
from marked_fourth import *
from itertools import combinations,permutations
from math import prod
class ZP:
 # A short independent polynomial in old z over the coefficient ring K[r].
 ctx=None
 def __init__(self,v):
  if isinstance(v,ZP):self.c=v.c;return
  self.c=list(v)if isinstance(v,list)else[self.ctx(v)]
  while self.c and self.c[-1].is_zero():self.c.pop()
 def __add__(self,o):
  b=ZP(o).c;a=self.c;Z=self.ctx(0);return ZP([(a[j]if j<len(a)else Z)+(b[j]if j<len(b)else Z)for j in range(max(len(a),len(b)))])
 __radd__=__add__
 def __neg__(self):return ZP([-v for v in self.c])
 def __sub__(self,o):return self+-ZP(o)
 def __rsub__(self,o):return ZP(o)+(-self)
 def __mul__(self,o):
  b=ZP(o).c;a=self.c
  if not a or not b:return ZP([])
  return ZP(mul(a,b))
 __rmul__=__mul__
 def __pow__(self,n):
  v=ZP(1)
  for _ in range(n):v=v*self
  return v
 def __eq__(self,o):return self.c==ZP(o).c
def polys(C,r,q,u,iv,dg,dr):
 O,I=C(0),C(1);ZP.ctx=C;Z=ZP([O,I])
 def inv(p):
  assert len(p.c)==1 and dg(p.c[0])==0;return ZP(iv(p.c[0]))
 mk,zp,g=gather(ZP(q),ZP(u),Z,ZP(r),ZP,inv)
 assert len(zp.c)==2;ns,ds=-zp.c[0],zp.c[1];assert dg(ns)==3 and dg(ds)==3 and dg(ns.gcd(ds))==0
 def hom(p,d):return sum((v*ns**j*ds**(d-j)for j,v in enumerate(p.c)),O)
 def hz(p):
  p=ZP(p);return hom(p,len(p.c)-1)
 def strip(F,gu,chosen):
  product=I;named=dict(gu)
  for name in chosen:product*=named[name]
  qu=[dr(x,product)for x in F];assert all(y.is_zero()for w,y in qu)
  return [w for w,y in qu]
 old=g['old'];D,Y=g['D'],g['Y'];gu=[('eta',ds)]+[('zo'+str(i),hz(Z-o))for i,o in enumerate(old)if i!=3]+[('sc',hz(g['sc'])),('D',hz(D))]+[('r'+str(k),hz(ZP(r)-o))for k,o in enumerate(old+[ZP(4*q)])]+[('e'+str(k),hz(Y-D*(ZP(r)+o)))for k,o in enumerate(old+[ZP(r)])]
 k0,k1=mk(ZP(0)),mk(ZP(1));rows=[];rs=[]
 rowdiv=[['zo4','r0'],['zo4','r1'],['zo4','r2'],['r3'],['sc','r4'],[]]
 for idx,(a,b) in enumerate(zip(k0,k1)):
  v=[x for xx,yy in zip(a,b)for x in(xx,yy-xx)];d=max(len(w.c)-1 for w in v);vv=[hom(w,d)for w in v];ss=strip(vv,gu,rowdiv[idx]);rows.append([ss[2*j:2*j+2]for j in range(4)]);rs.append([d,rowdiv[idx]])
 ffs=[];ms=[]
 for ids in combinations(range(6),4):
  F=[O]*5
  for per in permutations(range(4)):
   s=(-1)**sum(per[k]>per[j]for j in range(4)for k in range(j));y=[I]
   for i,j in zip(ids,per):y=mul(y,rows[i][j])
   F=[w+s*v for w,v in zip(F,y)]
  selected=([("eta"if j==5 else "zo"+str(j))for j in ids if j!=3]if 3 in ids else []);mm=strip(F,gu,selected);ffs.append(mm);ms.append(selected)
 return (ns,ds),ffs,rs,ms
