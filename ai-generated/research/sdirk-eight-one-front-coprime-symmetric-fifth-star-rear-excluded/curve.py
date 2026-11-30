from headsymmetric import *
from flint import fmpq_poly as QP,fmpz_poly as ZP,nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from functools import lru_cache
from math import comb
from collections import Counter
import gzip,json,time
sys.set_int_max_str_digits(0)
class K:
 def __init__(self,a=0,b=0):
  if isinstance(a,K):self.a,self.b=a.a,a.b
  else:self.a=a if isinstance(a,QP) else QP([a]);self.b=b if isinstance(b,QP) else QP([b])
 def __add__(self,y):y=K(y);return K(self.a+y.a,self.b+y.b)
 __radd__=__add__
 def __neg__(self):return K(-self.a,-self.b)
 def __sub__(self,y):return self+-K(y)
 def __rsub__(self,y):return K(y)+-self
 def __mul__(self,y):
  y=K(y);a,b=self.a,self.b;c,d=y.a,y.b
  return K(a*c+(b*d)/2,a*d+b*c)
 __rmul__=__mul__
 def __truediv__(self,k):return K(self.a/k,self.b/k)
 def __pow__(self,n):
  assert n>=0
  if n==0:return K(1)
  b=self**(n//2);r=b*b;return r*self if n%2 else r
 def __eq__(self,y):y=K(y);return self.a==y.a and self.b==y.b
 def deg(self):return max(self.a.degree(),self.b.degree())
 def norm(self):return self.a*self.a-self.b*self.b/2
 def divr(self,q):
  a,r=divmod(self.a,q);b,s=divmod(self.b,q);assert not r and not s;return K(a,b)
def primitive_many(zs):
 d=None
 for z in zs:
  for q in (z.a,z.b):d=q if d is None else d.gcd(q)
 assert d;return [z.divr(d) for z in zs],d.degree()
X=K(QP([0,1]));V=K(0,1);A0=2+2*V;B0=2-2*V
def pval(p,z):
 a=z*0
 for u in p[::-1]:a=a*z+u
 return a
def termmul(a,b):
 z=a[0]*0;out=[z]*(len(a)+len(b)-1)
 for j,x in enumerate(a):
  for k,y in enumerate(b):out[j+k]+=x*y
 return out
def trans(m,S0,S1,n):
 return sum((K(c)*(V**w)*(X**g)*S0**j*S1**(n-j) for (z,j,g,p,w),c in m.to_dict().items()),K(0))
def headcurve():
 ep,P,N,q0,q1,h,t0,t1,a0,a1=source();C3=S**3-18*S*S+99*S-156;A=1680*X**4-840*X**3+180*X**2-20*X+1;B=6720*X**4-4200*X**3+1080*X**2-140*X+8;assert A.a.gcd(B.a)==1
 assert not divmod(h,C3)[1];assert trans(divide(ep,C3),B,A,1)==0
 z=[trans(f,B,A,6) for f in (q0,q1,h,t0,t1,a0,a1)];z,pow0=primitive_many(z)
 Pn=B0*(B-3*A)*(B-6*A)-6*A*A;Pu=B-(A0+5)*A;Pd=A*Pu
 print('symmetric head physical ratio finite',pow0,[v.deg() for v in z],flush=True)
 return A,B,Pd,Pn,Pu,z
def derivs(L,k):
 for i in range(k):L=[j*v for j,v in enumerate(L)][1:]
 return L
def primitive_int(p):
 if not p:return ZP([])
 Z=p.numer();return Z//Z.content()
def rad(p):
 if not p:return ZP([])
 a=p//p.gcd(p.derivative());return a//a.content()
@lru_cache(None)
def geom():
 Ad,Sn,Pd,Pn,Pu,hs=headcurve();q0,q1,H,T0,T1,A1,A2=hs;g=X;x=1-g;t=1-2*g;L=[1,-20,90,-140,70];l=lambda z:pval(L,z);p0=g*q0;q=lambda z:p0+q1*z
 def val(u):
  C=x-g*u;D=x-g*(2-u);return ((2-u)*l(C)*q(D)*q(x)-u*l(D)*q(C)*q(x)+2*(u-1)*(1+2*u-u*u)*l(x)*q(C)*q(D))/(u*(u-1)*(u-2))
 p3,p4=val(3),val(4);f2=(p4-p3)/5;n=4*f2-p3;d=f2.divr(X.a**2);(n,d),nd=primitive_many([n,d]);qt=q(t);qx=q(x);us=d*qt*qt-q1*q1*n
 uh=qt*(l(t)*d*d+pval(derivs(L,2),t)*n*d/2+70*n*n)-q1*n*(pval(derivs(L,1),t)*d+pval(derivs(L,3),t)*n/6)
 k=2*g*g*d-n;rx=k*l(x)*us;rt=g*g*qx*uh;rho=[-t*rx+x*rt,rx-rt]
 G=termmul(termmul([-g*A0,K(1)],[-x,K(1)]),termmul([g*g*Pn,-g*Sn*Pu,Pd],[d*t*t-n,-2*t*d,d]))
 mL=QP(L)/70;pr=mL.coeffs();w=QP([sum(pr[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);inv=w.xgcd(mL);assert inv[0]==1
 def rem(z):
  z=z.copy();o=K(0)
  for j in range(len(z)-1,3,-1):
   u=z[j]
   for i in range(4):z[j-4+i]-=u*pr[i]
  return (z+[o]*4)[:4]
 V0=rem(termmul(termmul(rho,termmul([p0,q1],[p0,q1])),list(map(K,inv[1].coeffs()))));M=[rem([K(0)]*j+G) for j in range(3)]+[V0]
 def m(i,j,q0,q1):return M[q0][i]*M[q1][j]-M[q0][j]*M[q1][i]
 f=K(0)
 for i,j in itertools.combinations(range(4),2):
  k0,k1=[e for e in range(4) if e not in (i,j)];f+=(-1)**(i+j+1)*m(0,1,i,j)*m(2,3,k0,k1)
 GA=g*A0;Sphys=Sn*Pu;N3=lambda z: Pd*z*z-g*Sphys*z+g*g*Pn
 # Resultant of per-tail, pair over x=t+-sqrt(omega) with E(X)=PD X²-g Sphys X+g² Pn.
 J0=d*(Pd*t*t-g*Sphys*t+g*g*Pn)+Pd*n;J1=2*Pd*t-g*Sphys
 Gs={'denS':Ad,'denP':Pu,'diag':g,'Hprod':H,'q1':q1,'pole':sum((L[i]*(-p0)**i*q1**(4-i) for i in range(5)),K(0)),'qx':qx,'qpair':us,'rearlead':d,'qA':q(GA),'qearlypair':Pd*q0*q0+Sphys*q0*q1+Pn*q1*q1,'live9':k,'tailpair':n,'tail10':n-g*g*d,'headpair':Sn*Sn*Pd-4*Pn*Ad*Ad,'aEarly':Pd*A0*A0-Sphys*A0+Pn,'bEarly':Pd*B0*B0-Sphys*B0+Pn,'Ax':GA-x,'Atail':d*(GA-t)**2-n,'PEnd':N3(x),'Ptail':J0*J0-d*n*J1*J1}
 print('symmetric rear physical ratio',nd,n.deg(),d.deg(),'original univariate necessary primary',f.deg(),'absolute',f.norm().degree(),flush=True);return f,Gs,(Ad,Sn,Pd,Pn,Pu,hs,n,d)
def red(z,p,v):
 def r(f):return nmod_poly([int(c.p)*pow(int(c.q),-1,p) for c in f.coeffs()],p)
 return r(z.a)+v*r(z.b)
def at(z,g,p,v):
 def rr(q):return pval([g*0+int(c.p)*pow(int(c.q),-1,p) for c in q.coeffs()],g)
 return rr(z.a)+v*rr(z.b)
def analyze(p,v):
 f,gs,params=geom();q=red(f,p,v);q=q/q.leading_coefficient();r=q;supp={};n0=q//q.gcd(q.derivative())
 for nm,U in gs.items():
  u=red(U,p,v);assert u.degree()==U.deg();c=r.gcd(u)
  if c.degree()>0:
   while (A:=r.gcd(u)).degree()>0:r=r//A
   supp[nm]=c.degree()
 print('symmetric residue physical scalar',p,v,q.degree(),'distinct',n0.degree(),'good',r.degree(),'squarefreedup',r.gcd(r.derivative()).degree(),'guards',supp,flush=True);return r
if __name__=='__main__':analyze(20353,2922)
