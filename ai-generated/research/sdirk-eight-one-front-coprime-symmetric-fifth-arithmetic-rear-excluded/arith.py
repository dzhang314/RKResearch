from pathlib import Path
import sys,itertools
old=Path(__file__).resolve().parent.parent/'sdirk-eight-one-front-coprime-symmetric-fifth-star-rear-excluded';sys.path.insert(0,str(old))
from curve import *
from saturation import divq,divexact,prim
class P:
 def __init__(self,v=0):
  self.c=v.c.copy() if isinstance(v,P) else [K(z) for z in v] if isinstance(v,(list,tuple)) else [K(v)]
  while self.c and self.c[-1]==0:self.c.pop()
 def __add__(self,v):v=P(v);return P([(self.c[i] if i<len(self.c) else K(0))+(v.c[i] if i<len(v.c) else K(0)) for i in range(max(len(v.c),len(self.c)))])
 __radd__=__add__
 def __neg__(self):return P([-a for a in self.c])
 def __sub__(self,v):return self+-P(v)
 def __rsub__(self,v):return P(v)-self
 def __mul__(self,v):
  v=P(v);return P(termmul(self.c,v.c)) if self.c and v.c else P(0)
 __rmul__=__mul__
 def __truediv__(self,n):return P([c/n for c in self.c])
 def __pow__(self,n):
  if n==0:return P(1)
  h=self**(n//2);q=h*h;return q*self if n%2 else q
 def __eq__(self,v):return self.c==P(v).c
 def deg(self):return len(self.c)-1
 def grades(self):return (self.deg(),max([c.deg() for c in self.c] or [-1]))
def polval(p,z):return pval(list(p),z)
def det4(M):
 def m(i,j,q0,q1):return M[q0][i]*M[q1][j]-M[q0][j]*M[q1][i]
 f=P(0)
 for i,j in itertools.combinations(range(4),2):
  k,l=[a for a in range(4) if a not in (i,j)];f+=(-1)**(i+j+1)*m(0,1,i,j)*m(2,3,k,l)
 return f
@lru_cache(None)
def get():
 Ad,Sn,Pd,Pn,Pu,hs=headcurve();q0,q1,delta,t0,t1,a0,a1=hs;Ad,Sn,Pd,Pn,Pu,q0,q1=map(P,(Ad,Sn,Pd,Pn,Pu,q0,q1));u=P([0,1]);g=P(X);x=1-g;c=x-g*u;y=x-2*g*u;ga=g*A0;H=-2+u+4*u*u-u**3;J=4*u**3-12*u*u+3*u+2;k=1+2*u-u*u
 L=[1,-20,90,-140,70];l=lambda z:pval(L,z);q=lambda z:g*q0+q1*z;lx,lc,ly=l(x),l(c),l(y);qx,qc,qy=q(x),q(c),q(y)
 tail0=H*ly*qc*qx+2*J*lc*qy*qx-k*J*lx*qc*qy;assert tail0.c[:2]==[K(0),K(0)];T=P(tail0.c[2:]);Tc,pow0=primitive_many(T.c);T=P(Tc);assert pow0==0 and T.grades()==(5,38)
 A=k*lx*qc;B=lc*qx;rho=[-c*A+x*B,A-B]
 mL=QP(L)/70;pr=mL.coeffs();W=QP([sum(pr[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);inv=W.xgcd(mL);assert inv[0]==1
 def rem(z):
  z=z.copy()
  for j in range(len(z)-1,3,-1):
   k=z[j]
   for i in range(4):z[j-4+i]-=k*pr[i]
  return (z+[P(0)]*4)[:4]
 GG=termmul(termmul([-ga,P(1)],[-x,P(1)]),termmul([g*g*Pn,-g*Sn*Pu,Pd],termmul([-c,P(1)],[-y,P(1)])))
 V0=rem(termmul(termmul(rho,termmul([g*q0,q1],[g*q0,q1])),list(map(P,inv[1].coeffs()))));M=[rem([P(0)]*j+GG) for j in range(3)]+[V0];F=det4(M);fdeg=F.grades()
 # Any rational common coefficient factors must later be verified nonzero at original physical data.
 fc,fpow=primitive_many(F.c);ct=next(z.a//y.a for z,y in zip(F.c,fc) if y.a);assert ct==QP([1,-20,90,-140,70])/70;F=P(fc);uval=0
 while F.c and F.c[0]==0:F=P(F.c[1:]);uval+=1
 assert uval==1 and F.grades()==(9,94);print("paid Legendre-terminal content and actual nonzero terminal gap",fpow,uval,flush=True)
 print('symmetric-arithmetic tail, nodal determinant original grades',T.grades(),pow0,fdeg,F.grades(),fpow,flush=True)
 return T,F,hs,(Ad.c[0],Sn.c[0],Pd.c[0],Pn.c[0],Pu.c[0])
def modpoly(PP,p,v,sh=0):
 from flint import nmod_mpoly_ctx
 C=nmod_mpoly_ctx.get(('t','u'),p);t,u=C.gens()
 return sum((sum((int(c)*(t-sh*u)**i for i,c in enumerate(red(z,p,v).coeffs())),C.constant(0))*u**j for j,z in enumerate(PP.c)),C.constant(0))
def projection(p,v,tilt=0):
 T,F,hs,pars=get();t=modpoly(T,p,v,tilt);f=modpoly(F,p,v,tilt);res=t.resultant(f,1);r=nmod_poly([int(res.to_dict().get((i,0),0)) for i in range(res.degrees()[0]+1)],p);sf=r//r.gcd(r.derivative());print('arithmetic resultant test',p,v,tilt,t.degrees(),f.degrees(),r.degree(),sf.degree(),flush=True);return t,f,r
if __name__=='__main__':
 for p,v in [(20353,2922),(28921,6095)]:projection(p,v)
