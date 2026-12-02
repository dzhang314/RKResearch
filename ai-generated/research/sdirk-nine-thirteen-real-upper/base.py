"""Degree-24 exact coefficient field; arithmetic never adjoins any of the five stage-pair square roots."""
from flint import fmpq_poly as P,fmpq as QQ
from flint.types._gr import gr_nf_ctx
from math import comb,factorial
D8=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
C3=[4,3,-6,1]
def build():
 import sympy as s
 x,z=s.symbols('x z');Q=sum(a*(x-z)**i for i,a in enumerate(D8));C=sum(a*z**i for i,a in enumerate(C3));subs=s.subresultants(Q,C,z);lin=s.Poly(subs[-2],z);assert lin.degree()==1
 poly=lambda a:P([int(b)for b in reversed(s.Poly(a,x,domain=s.ZZ).all_coeffs())]);N=poly(subs[-1]);N=N/N.leading_coefficient();u=poly(lin.nth(1));v=poly(lin.nth(0));g,uu,_=u.xgcd(N);assert g==P([1]);zp=(-uu*v)%N;qp=P([0,1])-zp;assert N.degree()==24 and len(N.factor()[1])==1 and not (P(D8)(qp)%N)and not(P(C3)(zp)%N)
 F=gr_nf_ctx.new(N);xx=F.gen();ev=lambda p:sum((F(a)*xx**j for j,a in enumerate(p)),F(0));return F,ev(qp),ev(zp),N,qp,zp
def mul(a,b):
 return [sum((a[i]*b[n-i]for i in range(max(0,n-len(b)+1),min(n+1,len(a)))),0)for n in range(len(a)+len(b)-1)]
def ev(a,x):
 t=0*x
 for y in reversed(a):t=t*x+y
 return t
def zero(x):return x.is_zero()if hasattr(x,'is_zero')else x==0
def inverse(A,B):
 n=len(A[0]);E=[list(r)+[s]for r,s in zip(A,B)];i=0
 for col in range(n):
  k=next((k for k in range(i,len(E))if not zero(E[k][col])),None)
  if k is None:continue
  E[k],E[i]=E[i],E[k];s=E[i][col];E[i]=[q/s for q in E[i]]
  for k in range(len(E)):
   if k!=i and not zero(E[k][col]):
    s=E[k][col];E[k]=[a-s*b for a,b in zip(E[k],E[i])]
  i+=1
 assert i==n and all(zero(r[-1])for r in E[i:]);return [r[-1]for r in E[:n]]
class Model:
 def __init__(self,F,q):
  self.F=F;self.T=7*q+2;self.q=q;self.o,self.e=F(0),F(1);T=self.T
  self.mm=[[sum((F(comb(n,i)*comb(k,j)*(-1)**(n-i+k-j)*factorial(j))*T**(i+j)/factorial(i+j+1)for j in range(k+1)for i in range(n+1)),self.o)for k in range(9-n)]for n in range(8)]
  self.L=[[sum((F(comb(k,j)*comb(j,i)*(-1)**(k-j))/factorial(j)for j in range(i,k+1)),self.o)for i in range(k+1)]for k in range(8)]
 def mu(self,j,f):assert len(f)<=len(self.mm[j]);return sum((a*b for a,b in zip(self.mm[j],f)),self.o)
class Block:
 def __init__(self,F,*p):
  self.F=F;self.o,self.e=F(0),F(1);self.dim=len(p)
  if len(p)==1:self.h=p[0];self.x=[p[0]]
  else:self.p,self.s=p;self.x=[self.o,self.e];assert not zero(self.s*self.s-4*self.p)
 def scalar(self,t):return [t]+[self.o]*(self.dim-1)
 def add(self,a,b):return [x+y for x,y in zip(a,b)]
 def sub(self,a,b):return [x-y for x,y in zip(a,b)]
 def scale(self,a,x):return [v*x for v in a]
 def mul(self,a,b):
  if self.dim==1:return [a[0]*b[0]]
  aa,bb=a;cc,dd=b;t=bb*dd;return [aa*cc-self.p*t,aa*dd+bb*cc+self.s*t]
 def inv(self,a):
  if self.dim==1:return [self.e/a[0]]
  aa,bb=a;c=aa+self.s*bb;t=aa*c+self.p*bb*bb
  return [c/t,-bb/t]
 def div(self,a,b):return self.mul(a,self.inv(b))
 def ev(self,f):
  v=self.scalar(self.o)
  for a in reversed(f):v=self.add(self.scalar(a),self.mul(self.x,v))
  return v
 def tr(self,x):return x[0]if self.dim==1 else 2*x[0]+self.s*x[1]
 def dual(self,x):return [self.tr(x)]if self.dim==1 else [self.tr(x),self.tr(self.mul(x,self.x))]
 def read(self,v):
  if self.dim==1:return [v[0]]
  w,z=v;d=self.s*self.s-4*self.p;return [((self.s*self.s-2*self.p)*w-self.s*z)/d,(2*z-self.s*w)/d]
def flat(v):return [a for b in v for a in b]
