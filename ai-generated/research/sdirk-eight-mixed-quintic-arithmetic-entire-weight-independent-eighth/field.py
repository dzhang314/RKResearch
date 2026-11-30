"""Finite univariate source witnesses over F_p[U]/h; no Boolean coercion of extension scalars."""
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,nmod_poly as NP
from functools import reduce
from itertools import combinations
class Field:
 def __init__(self,h,p):
  self.h=h;self.p=p;hh=list(map(int,h.coeffs()));self.K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(hh),var='g');self.R=fq_default_poly_ctx(self.K);self.U=self.K.gen();assert self.R(hh)(self.U).is_zero();self.wit=self.K(1);self.counts={}
 def note(self,x):
  assert not x.is_zero();self.wit*=x
 def count(self,tag):self.counts[tag]=self.counts.get(tag,0)+1
 def fourth(self,P):
  ds={}
  for (u,s),a in P.to_dict().items():ds.setdefault(s,{})[u]=int(a)
  z=[]
  for i in range(P.degrees()[1]+1):
   d=ds.get(i,{});t=NP([d.get(k,0) for k in range(1+max(d,default=-1))],self.p)%self.h;z.append(self.K(list(map(int,t.coeffs()))))
  return self.R(z)
 def lift(self,z):return NP([int(q) for q in z.to_list()],self.p)
 def det(self,M):
  z=self.K(1);A=[r[:] for r in M]
  for i in range(len(M)):
   j=next((j for j in range(i,len(M)) if not A[j][i].is_zero()),None)
   if j is None:return self.K(0)
   if i!=j:A[i],A[j]=A[j],A[i];z=-z
   u=A[i][i];z*=u
   for j in range(i+1,len(A)):
    t=A[j][i]/u
    if not t.is_zero():A[j]=[a-t*b for a,b in zip(A[j],A[i])]
  return z
 def res(self,f,g):
  n,m=f.degree(),g.degree();a=[f[i] for i in range(n,-1,-1)];b=[g[i] for i in range(m,-1,-1)];zero=self.K(0)
  if n<0 or m<0:return zero
  M=[[zero]*i+a+[zero]*(m-i-1) for i in range(m)]+[[zero]*i+b+[zero]*(n-i-1) for i in range(n)];return self.det(M)
 def allgcd(self,ps):
  p=[q for q in ps if not q.is_zero()];assert p
  g=reduce(lambda a,b:a.gcd(b),p)
  other=[]
  for t in p:
   a,b=divmod(t,g);assert b.is_zero();other.append(a)
  a=max(other,key=lambda q:q.degree());self.note(a.leading_coefficient())
  if a.degree()>0:
   for i in range(1,64):
    h=sum((t*self.K(pow(i,j,self.p)) for j,t in enumerate(other)),self.R([]));z=self.res(a,h)
    if not z.is_zero():self.note(z);break
   else:raise AssertionError('no single complete gcd witness')
  return g
 def kernel(self,rows):
  k=len(rows[0]);A=[r[:] for r in rows];cd=[];j=0
  for i in range(k):
   t=next((m for m in range(j,len(A)) if not A[m][i].is_zero()),None)
   if t is None:continue
   A[j],A[t]=A[t],A[j];u=A[j][i];self.note(u);A[j]=[v/u for v in A[j]]
   for m in range(len(A)):
    if m!=j:
     a=A[m][i]
     if not a.is_zero():A[m]=[x-a*q for x,q in zip(A[m],A[j])]
   cd.append(i);j+=1
  ans=[]
  for i in range(k):
   if i in cd:continue
   q=[self.K(0)]*k;q[i]=self.K(1)
   for j,m in enumerate(cd):q[m]=-A[j][i]
   assert all(sum((z*t for z,t in zip(q,r)),self.K(0)).is_zero() for r in rows);ans.append(q)
  return ans
def polynomial_det(M,R):
 if len(M)==1:return M[0][0]
 return sum(((-1)**i*a*polynomial_det([r[:i]+r[i+1:] for r in M[1:]],R) for i,a in enumerate(M[0])),R([]))
