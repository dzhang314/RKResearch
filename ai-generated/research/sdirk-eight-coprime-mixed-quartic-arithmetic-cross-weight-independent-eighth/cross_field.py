"""Exact power-field gcd with verified rational reconstruction and full-leading modular upper bound."""
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpq_poly,fmpq,nmod_poly
from sympy import nextprime
from math import isqrt,gcd
class NF:
 def __init__(self,n):
  self.n=n/n.leading_coefficient();self.one=fmpq_poly([1]);self.zero=fmpq_poly([])
  assert self.n.degree() in (2,4) and len(self.n.factor()[1])==1 and self.n.factor()[1][0][0].degree()==self.n.degree()
 def m(self,u,v):return u*v%self.n
 def inv(self,u):
  d,x,_=u.xgcd(self.n);assert d.degree()==0;return (x/d[0])%self.n
 def tr(self,a):
  a=list(a)
  while a and not a[-1]:a.pop()
  return a
 def mon(self,a):
  a=self.tr(a)
  if not a:return []
  z=self.inv(a[-1]);return [self.m(v,z) for v in a]
 def div(self,a,b):
  b=self.mon(b);a=self.tr(a);quo=[self.zero]*max(0,len(a)-len(b)+1)
  for i in range(len(quo)-1,-1,-1):
   u=a.pop();quo[i]=u
   for j,v in enumerate(b[:-1]):a[i+j]-=self.m(u,v)
  return self.tr(quo),self.tr(a)
 def rem(self,a,b):return self.div(a,b)[1]
def rr0(r,M):
 n=isqrt(M//2);h,u=M,r;s,t=0,1
 while u>n:k=h//u;h,u=u,h-k*u;s,t=t,s-k*t
 if not t or abs(t)>n or gcd(u,t)!=1 or (u-r*t)%M:return None
 return fmpq(u,t)
def common(E,A,B,label):
 A=E.tr(A);B=E.tr(B)
 if not B:return E.mon(A)
 if not A:return E.mon(B)
 if len(B)<len(A):A,B=B,A
 d0=len(A)-1;n=E.n.degree();old=None;N=1;k0=0
 for step in range(120):
  p=int(nextprime(2147483647-10000*step));poly=lambda a:nmod_poly(a,p);T=fmpz_mod_poly_ctx(p);cv=lambda f:poly([int(q.p)*pow(int(q.q),-1,p)%p for q in f.coeffs()])
  try:m=cv(E.n);l1,l2=[list(map(cv,u)) for u in (A,B)]
  except ValueError:continue
  if m.degree()!=n or m.gcd(m.derivative()).degree():continue
  rec=[]
  for f,e in m.factor()[1]:
   K=fq_default_ctx(modulus=T([int(a) for a in f.coeffs()]));Z=fq_default_poly_ctx(K);ins=lambda v:K(list(map(int,(v%f).coeffs())));a=Z([ins(v) for v in l1]);b=Z([ins(v) for v in l2])
   if a.degree()!=d0:break
   g=a.gcd(b);rec.append((f,g))
  else:
   d=g.degree()
   if any(h.degree()!=d for f,h in rec):continue
   if old is not None and len(old)<d:continue
   if old is None or len(old)>d:old=[[0]*n for _ in range(d)];N=1;k0=0
   iv=pow(N,-1,p)
   for j in range(d):
    v=poly([])
    for f,h in rec:
     g=m//f;o,iu,_=g.xgcd(f);v+=g*((iu*poly(list(map(int,h[j].to_list()))))%f)
    v%=m
    for i in range(n):old[j][i]+=N*(((int(v[i])-old[j][i])*iv)%p)
   N*=p;k0+=1
   if not k0%2:continue
   hs=[]
   for row in old:
    q=[rr0(k,N) for k in row]
    if None in q:break
    hs.append(fmpq_poly(q))
   else:
    cand=hs+[E.one]
    if not E.rem(A,cand) and not E.rem(B,cand):print('original power field gcd with exact divisibility and full-primary upper degree',label,d,k0,flush=True);return cand
 raise ArithmeticError((label,d0))
