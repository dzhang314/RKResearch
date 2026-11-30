import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-seven-ordinary-separate-eighth-no-terminal-double'))
from terminal import *
from flint import fmpq_mat
from functools import lru_cache
class Field:
 def __init__(self,fr):
  self.fr=fr;ch,o=geometry(fr);self.o=o;h=o[5];self.hs=rd(h*invc(cz(h,4,3)));assert self.hs.degrees()[4]==3
 def red(self,a):
  a=rd(a);s=self.hs
  while a and a.degrees()[4]>=3:
   n=a.degrees()[4];a=rd(a-cz(a,4,n)*ss**(n-3)*s)
  return a
 def mul(self,*es):
  a=iY
  for h in es:a=self.red(a*h)
  return a
 def at(self,a,i,x):
  z=zY
  for j in range(a.degrees()[i],-1,-1):z=self.red(x*z+cz(a,i,j))
  return z
 def mdiv(self,a,b,i):
  z=zY;x=Y.gens()[i];n=b.degrees()[i];assert cz(b,i,n)==1
  while a and a.degrees()[i]>=n:
   j=a.degrees()[i]-n;v=cz(a,i,j+n)*x**j;z+=v;a=self.red(a-v*b)
  return z,a
 def inv(self,a):
  rd0=self.red;hs=[rd0(tt**i*ss**j) for i,j in itertools.product(range(2),range(3))]
  def co(a):
   d=a.to_dict();assert all(not(e[1] or e[2] or e[3] or e[5]) for e in d);return [d.get((i,0,0,0,j,0),0) for i,j in itertools.product(range(2),range(3))]
  cols=[co(rd0(z*a)) for z in hs];M=fmpq_mat([[col[i] for col in cols] for i in range(6)]);out=M.solve(fmpq_mat([[1],[0],[0],[0],[0],[0]]));vv=rd0(sum(out[j,0]*z for j,z in enumerate(hs)));assert rd0(a*vv)==1;return vv
 def div(self,a,b,i):
  z=self.inv(cz(b,i,b.degrees()[i]));f,r=self.mdiv(a,self.red(z*b),i);return self.red(z*f),r
 def gcd(self,a,b,i):
  while b:a,b=b,self.div(a,b,i)[1]
  return self.red(a*self.inv(cz(a,i,a.degrees()[i])))
 def exact(self,a,b,i):
  q,r=self.mdiv(a,b,i);assert not r and self.red(q*b)==a;return q
def el(x,U):
 ls=leg(x,U);return [rd((x-U/2)*ls[4]-Q(4,63)*U**2*ls[3]),ls[4],ls[3]]
@lru_cache(None)
def masks(fr):
 V=Field(fr);R=V.red;t=rr;z=yy;U=1+t;sa,ta=[list(map(R,el(x,U))) for x in (ss,t)];hh=[R(sa[(i+1)%3]*ta[(i+2)%3]-sa[(i+2)%3]*ta[(i+1)%3]) for i in range(3)]
 # Two distinct true ordinary sites make a rank-two evaluation in the three Legendre columns.
 l=[V.exact(h,t-ss,3) for h in hh];om=R(sum(h*j for h,j in zip(l,el(z,U))));K=V.exact(om,R((z-ss)*(z-t)),5);A=cz(K,5,3);assert A==l[0] and K.degrees()[3:]==(9,2,3) and A.degrees()[3]==6
 print('MDS rank-two calibrated nodal frame; exact cubic complement',fr,'theta degree 9; leading theta degree 6',flush=True);return V,K
@lru_cache(None)
def characteristic(fr,rear):
 V,K=masks(fr);R=V.red;t=rr;U=1+t;z=yy;A=cz(K,5,3)
 if rear=='star':
  B=R(-cz(K,5,2)-2*(t-1)*A);P=R(sum(V.mul(cz(K,5,j),B**j,A**(3-j)) for j in range(4)))
 else:
  q=V.at(K,5,t-z);f=R(7*cz(q,5,3)*z*z+3*cz(q,5,2)*z+cz(q,5,1));P=R(q.resultant(f,5))
 e,n,d=(2,27,15) if rear=='star' else (1,36,30)
 H,rem=V.div(P,R(A**e),3);assert not rem and R(H*A**e)==P and (P.degrees()[3],H.degrees()[3])==(n,d)
 print('original reverse-phase diagonal; exact degree and genuine leading-cubic divisor',fr,rear,n,'leading power',e,'paid',d,flush=True);return V,H,K

def monic4fr(p,v,fr):
 X=nmod_poly([0,1],p);A=(2+2*v)%p;B=(2-2*v if fr=='star' else 3+4*v)%p
 return X**3-3*(1+(A+B)*pow(2,-1,p))*X**2+3*(A+B+A*B)*X-3*A*B
def irreducible(fr):
 p,v=(23,14) if fr=='star' else (17,3);assert 2*v*v%p==1 and len(monic4fr(p,v,fr).factor()[1])==1 and monic4fr(p,v,fr).factor()[1][0][0].degree()==3
 print('original fourth cubic irreducibility at simple head place',fr,p,v,flush=True)
