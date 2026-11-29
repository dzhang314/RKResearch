"""Exact Newton-polygon upper degree and rational initial common roots at the fourth infinity."""
from ratios import *
from fractions import Fraction as Fr
def hull(pts):
 z=[]
 for x,h in enumerate(pts):
  if h<0:continue
  while len(z)>1 and (zx:=(h-z[-1][1])*(z[-1][0]-z[-2][0]))>=(z[-1][1]-z[-2][1])*(x-z[-1][0]):z.pop()
  z.append((x,h))
 return z
def newton(a,b,details=True):
 A=[q.degree() for q in a];B=[q.degree() for q in b];ha=hull(A);tot=(len(b)-1)*A[-1];data=[]
 if ha[0][0]>0:
  assert B[0]>=0;tot+=ha[0][0]*B[0]
 for (i,v),(j,w) in zip(ha,ha[1:]):
  d=Fr(v-w,j-i);m=max(Fr(l+k*d) for k,l in enumerate(B) if l>=0);tot+=(j-i)*m
  if details:
   aa=Z([q.leading_coefficient() if q and q.degree()+k*d==v+i*d else 0 for k,q in enumerate(a)]);bb=Z([q.leading_coefficient() if q and q.degree()+k*d==m else 0 for k,q in enumerate(b)]);g0=aa.gcd(bb);x=Z([0,1]);g1=g0
   while g1.degree()>0 and g1[0]==0:g1=g1//x
   data.append((i,j,str(d),aa.degree(),bb.degree(),[(n.degree(),e,str(n)[:70]) for n,e in g1.factor()[1]]))
 assert tot.denominator==1;print('tropical fourth degree bound',int(tot),data,flush=True);return int(tot)
def save_pair(ix):
 name='arith-clean-shared-'+str(ix)+'.gz';path=cache(name)
 if path.exists():
  with gzip.open(path,'rb') as io:co=pickle.load(io)
  return ctx.from_dict({(0,j,k,0,0):c for (j,k),c in co.items()})
 p=pair(ix);a=dz(p);co={(j,k):int(c) for k,q in enumerate(a) for j,c in enumerate(q.coeffs()) if c}
 with gzip.open(path,'wb') as io:pickle.dump(co,io)
 return ctx.from_dict({(0,j,k,0,0):c for (j,k),c in co.items()})
if __name__=='__main__':
 for n,(F,H) in enumerate([mirror(4)[:2],universal()[:2],midrows()[:2],geom()[:2]]):print('prior test',n,flush=True);newton(dz(F),dz(H))
 G=save_pair(0)
 for i in (4,5):
  F=placement(i)[-1];print('actual arithmetic early',i,flush=True);newton(dz(F),dz(G));modproj(F,G,65537,0,'arithEarlySixth'+str(i))
