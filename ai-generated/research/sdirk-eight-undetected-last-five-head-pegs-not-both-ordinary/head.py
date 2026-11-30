"""Genuine original Q(v)[gamma] GCD or the exact three-site determinant, for each chronological assignment."""
import sys,itertools
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-noncubic-fifth-eighth'))
from original import *
ROOT=Path(__file__).resolve().parent
class Head:
 inv=staticmethod(invc)
 def mul(self,*xs):
  z=iY
  for e in xs:z=rd(z*e)
  return z
 def gcd(self,a,b,i):
  assert i==2
  while b:
   c=invc(cz(b,i,b.degrees()[i]))
   while a and a.degrees()[i]>=b.degrees()[i]:
    j=a.degrees()[i];a=rd(a-rd(c*cz(a,i,j))*gg**(j-b.degrees()[i])*b)
   a,b=b,a
  return rd(a*invc(cz(a,i,a.degrees()[i])))
def one(fr,re,i,j):
 V=Head();R=rd;A,B=geometry(fr)[1][:2];G=gg;x=1-G
 if i<8 or j<8:
  e,f,k=(A,B,j) if i<8 else (B,A,i)
  K=R(Az(physK(),5,e));HH=R(Az(projections(re),5,e));a=cz(K,3,3);b=cz(K,3,2);z=G*f
  if k in (6,7):parents=[R(a*(z+2*(x-G))+b)] if re=='star' else []
  elif k==10:parents=[R(z-x)]
  else:
   u=(x-z) if k==9 or re=='star' else (x-z)/2;d=2*G-u if re=='star' else 2*u;other=x-d if k==9 or re=='star' else x-u;parents=[R(Az(K,3,z)),R(Az(K,3,other))]
  if k in (6,7) and re=='arithmetic':
   # The remaining two roots are x-w,x-2w. Their sum after fixing z gives w=(2x+z+b/a)/3.
   W=R(2*x*a+z*a+b);D=3*a
   parents=[R(Az(K,3,z))]+[R(sum(cz(K,3,h)*(x*D-j*W)**h*D**(3-h) for h in range(4))) for j in (1,2)]
  d=HH
  for f0 in parents:d=V.gcd(d,f0,2)
  assert d==1 and all(not any(a[3:]) for f in [HH]+parents for a in f.to_dict());return 'gcd',HH,parents
 else:
  if 10 in (i,j):
   t,f,k=(A,B,j) if i==10 else (B,A,i)
   if re=='star':u=t-f if k==9 else R(2-(t-f))
   else:u=t-f if k==9 else (t-f)/2
  else:
   n9,n8=(A,B) if i==9 else (B,A)
   t=(2+n9+n8)/2 if re=='star' else 2*n9-n8;u=t-n9
  t,u=R(t),R(u);d=R(2-u if re=='star' else 2*u)
  assert R(1+t)
  gamma=V.inv(R(1+t));vals=[R(gamma*n) for n in (t,t-u,t-d)]
  assert len(set(map(str,vals)))==3
  Vals=[el(n,iY) for n in vals];det=R(sum((-1)**sum(pp[i]>pp[j] for i,j in ((0,1),(0,2),(1,2)))*V.mul(*(Vals[i][pp[i]] for i in range(3))) for pp in itertools.permutations(range(3))));kap=R(1+2*u-u*u);assert det or ((fr,re,i,j)==('arithmetic','arithmetic',9,10) and not kap and R(u-(1+2*tt))==0);return 'det',det,(kap,Vals,u)
if __name__=='__main__':
 for fr,re in itertools.product(('star','arithmetic'),repeat=2):
  for i,j in itertools.permutations(range(6,11),2):
   typ,A,B=one(fr,re,i,j);print('original chronological placement',fr,re,i,j,typ,(A.degrees()[2] if typ=='gcd' else str(A)),flush=True)
