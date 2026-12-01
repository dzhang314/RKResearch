"""Truncated Laurent arithmetic with explicit error orders, and direct homogeneous substitution of the four raw affine minors."""
from liftinf import *
class Coef:
 def __init__(self,M,red=False,p=0,f=None):
  self.M=Q(M);self.red=red;self.p=p
  if red:self.K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f))),var='j')if f.degree()>1 else fq_default_ctx(p,1);self.y=self.K.gen()if f.degree()>1 else self.K(-int(f[0])*pow(int(f[1]),-1,p)%p)
 def __call__(self,x):
  if self.red:
   if hasattr(x,'to_list'):return x
   if isinstance(x,Q):
    y=self.K(0);den=int(x.denom());assert den%self.p
    for w in list(x.numer())[::-1]:y=y*self.y+int(w)%self.p
    return y/den
   if isinstance(x,fmpq):return self.K(int(x.numer())%self.p)/(int(x.denom())%self.p)
   return self.K(int(x)%self.p)
  return (x%self.M if isinstance(x,Q)else Q([x]))
 def mul(self,x,y):return x*y if self.red else (x*y)%self.M
 def inv(self,x):
  if self.red:return self(1)/x
  a,b,_=x.xgcd(self.M);assert a==1;return b%self.M
class Jet:
 ring=None;N=20
 def __init__(self,lo,a,end=None):
  while a and a[-1].is_zero():a.pop()
  i=0
  while i<len(a)and a[i].is_zero():i+=1
  self.a=a[i:];self.lo=lo+i if self.a else (end if end is not None else 100000);self.end=end
 def __repr__(self):return str((self.lo,self.end,len(self.a),self.a[0]if self.a else 'O'))
 @classmethod
 def mono(cls,n,x):return cls(n,[cls.ring(x)])
 @classmethod
 def con(cls,x):return x if isinstance(x,cls)else cls.mono(0,x)
 def get(self,n):
  t=n-self.lo;return self.a[t]if 0<=t<len(self.a) else self.ring(0)
 def trunc(self,end):return Jet(self.lo,self.a[:max(0,end-self.lo)],min(self.end,end)if self.end is not None else end)
 def __add__(self,b):
  b=Jet.con(b);lo=min(self.lo,b.lo);end=min(self.end if self.end is not None else 100000,b.end if b.end is not None else 100000)
  hi=min(end,max(self.lo+len(self.a)if self.a else lo,b.lo+len(b.a)if b.a else lo))
  return Jet(lo,[self.get(i)+b.get(i)for i in range(lo,hi)],end if end<100000 else None)
 __radd__=__add__
 def __neg__(self):return Jet(self.lo,[-x for x in self.a],self.end)
 def __sub__(self,b):return self+-Jet.con(b)
 def __rsub__(self,b):return b+(-self)
 def __mul__(self,b):
  b=Jet.con(b);lo=self.lo+b.lo
  if (not self.a and self.end is None)or(not b.a and b.end is None):return Jet(0,[],None)
  end=min((self.end+b.lo)if self.end is not None else 100000,(b.end+self.lo)if b.end is not None else 100000)
  top=lo+len(self.a)+len(b.a)-1 if self.a and b.a else lo;hi=min(end,top,lo+self.N)
  if hi<top and hi<end:end=hi
  A=[self.ring(0)for _ in range(hi-lo)]
  for i,x in enumerate(self.a[:hi-lo]):
   if x.is_zero():continue
   for j,y in enumerate(b.a[:hi-lo-i]):
    if not y.is_zero():A[i+j]+=self.ring.mul(x,y)
  return Jet(lo,A,end if end<100000 else None)
 __rmul__=__mul__
 def __pow__(self,n):
  assert n>=0;t=Jet.mono(0,1);b=self
  while n:
   if n&1:t=t*b
   n//=2
   if n:b=b*b
  return t
def evalk(q,x,K):return K(q) if isinstance(q,Q) and q.degree()<1 else _eval(q,x,K)
def _eval(q,x,K):
 a=K(0)
 for c in list(q)[::-1]:a=K.mul(a,x)+K(c)
 return a
def qstored():
 C=fmpz_mpoly_ctx.get(('g','v','u'));g,v,u=C.gens();q,_=s.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);q=[(z//h)%(u*u-2*u-1)for z in q];hh=q[0].content()
 for z in q[1:]:hh=hh.gcd(z.content())
 out=[]
 for z in q:
  z=z//hh;D=z.to_dict();out.append([[Z([D.get((i,j,k),0)for i in range(z.degrees()[0]+1)])for j in range(z.degrees()[1]+1)]for k in range(2)])
 return out
def pairarr(s,U,Y,K):
 return _eval(s[0],Y,K)+K.mul(U,_eval(s[1],Y,K))
def hens(poly,U,Y,K,n):
 Jet.ring=K;Jet.N=n+4;D=pairarr(tuple(q.derivative()for q in poly[0]),U,Y,K);inv=K.inv(D);a=[Y];z=K(0)
 # Precompute Taylor coefficients at Y, then solve formal y=Y+h by forward convolution.
 C={}
 import math
 for l,pair in poly.items():
  if l>n:continue
  for k in range(1+max(q.degree()for q in pair)):
   if k+l>n:continue
   pp=tuple(Q([q[i]*math.comb(i,k)for i in range(k,q.degree()+1)])for q in pair);w=pairarr(pp,U,Y,K)
   if not w.is_zero():C[l,k]=w
 h=[z]*(n+1);pp=[[z]*(n+1)for i in range(n+1)];pp[0][0]=K(1)
 for m in range(1,n+1):
  # previous h[m] is zero in the residual
  for k in range(2,m+1):pp[k][m]=sum((K.mul(h[j],pp[k-1][m-j])for j in range(1,m-k+2)),z)
  r=sum((K.mul(x,pp[k][m-j])for (j,k),x in C.items()if j<=m and k<=m-j),z)
  h[m]=pp[1][m]=-K.mul(r,inv)
 return Jet(0,[Y]+h[1:],n+1)
def alp(poly,Y,U):
 K=Jet.ring;N=Jet.N;z=Jet(0,[]);res=z
 for j,pair in poly.items():
  if j>=N:continue
  ls=[]
  for i in range(1+max(q.degree()for q in pair)):ls.append(K(pair[0][i])+K.mul(U,K(pair[1][i])))
  while ls and ls[-1].is_zero():ls.pop()
  w=z
  for a in ls[::-1]:w=w*Y+Jet.mono(0,a)
  res+=w*Jet.mono(j,1)
 return res.trunc(N)
def raw(q,c,U,V):
 # Polynomial incidence using ordinary T+ scaled up by its constant 2u².
 g=Jet.mono(-1,1);u=Jet.mono(0,U);v=V;one=Jet.mono(0,1);h=s.o.head(g,u);r=s.o.head(g,v);Nh=s.o.N(h,g);Nr=s.o.N(r,g);I=s.o.integral
 def mark(h,a,d):return [d*x-a*(h[i]if i<len(h)else 0)for i,x in enumerate(s.o.C(h))]
 e2=mark(h,q[1],q[0]);r2=mark(r,q[2],q[0]);b=I(Nh,Nr);k=I(s.o.C(Nh),Nr);w=I(s.o.N(Nh,g),Nr);tr=I(s.o.N(Nh,g),r2);tn=I(s.o.N(e2,g),Nr)
 ls=[(g*(1+u),one),(g*(1+2*u),one),(q[1],q[0]),(w*I(s.o.C(Nh),r2)-tr*k,w*I(Nh,r2)-tr*b),(w*I(s.o.C(e2),Nr)-tn*k,w*I(e2,Nr)-tn*b),(q[0]-q[2],q[0])];rho=(tn,q[0]*w)
 bg=1+2*v-v*v;kv=4*v-bg*(2-v);ss=3*v-2;T=[2*ss*(1+v)-2*kv,-2*ss*(2+v)+4*kv,2*ss-kv];t0,t1,t2=T
 DD=[-6*kv-3*bg*t1-2*t2*(bg-1),6*kv-2*t2*(bg+1)];NN=[-6*bg*t0,6*bg*(t0-t1),3*bg*t1-6*bg*t2,2*bg*t2];Tf=[(1+u)*(1+2*u),-2-3*u,1];eps=12*u*u-2;P6=[-6*Tf[0],6*(Tf[0]-Tf[1]),3*Tf[1]-6,2]
 hom=lambda C,n,d:sum(a*n**j*d**(len(C)-1-j)for j,a in enumerate(C))
 def mul(P,n,d):return [(0 if j>=len(P)else -n*P[j])+(0 if j==0 else j*d*P[j-1])for j in range(len(P)+1)]
 mat=[]
 for i,(n,d)in enumerate(ls[:4]):
  P=[one]
  for j,(a,dd)in enumerate(ls[:5]):
   if i!=j:P=mul(P,a,dd)
  a6,d6=ls[5];E=g*d*I(mul(P,a6,d6),r);O=(n*d6-d*a6)*I(s.o.N(P,g),r);y=d-n;dd=g*d
  bet=6*bg*kv*dd*O-hom(DD,y,dd)*E;zz=6*bg*dd*hom(T,y,dd)*O-hom(NN,y,dd)*E;ph=hom(P6,n,dd)
  if i<3:rr=[ph*bet,eps*dd*zz,eps*y*zz]
  else:
   a3,d3=ls[2];ad=g*d3;rn,rd=rho;rr=[(rn*ad*ph-6*rd*(n*ad-a3*dd)*hom(Tf,n,dd))*bet,eps*ad*rn*dd*zz,eps*ad*rn*y*zz]
  mat.append(rr)
 return [s.det(mat[:i]+mat[i+1:])for i in range(4)]
def cases():
 W,S=shape();q=qstored()
 for c in [Fraction(0),Fraction(1),Fraction(1,2)]:
  n,sp,sh=shift_array(S,c,42);k,fields=primitive_faces(sp[0]);qt=[shift_array(z,c,0)for z in q]
  for M,U,Y in fields:
   yield c,sp,sh,qt,M,U,Y
def branch(c,sp,qt,M,U,Y,K,n):
 u,y=K(U),K(Y);vy=hens(sp,u,y,K,n);Jet.N=n;v=Jet.mono(0,fmpq(c.numerator,c.denominator))+Jet.mono(1,1)*vy
 qs=[alp(e,vy,u)*Jet.mono(k-n0,1)for n0,e,k in qt];d=raw(qs,c,u,v);assert all(r.a and r.end>r.lo for r in d);return d
