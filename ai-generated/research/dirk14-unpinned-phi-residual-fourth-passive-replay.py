#!/usr/bin/env python3
"""Four small unpinned DIRK14 clock norms; all arrays are exact int64."""
from itertools import combinations
from math import comb,prod
import numpy as np
L=[-1,56,-756,4200,-11550,16632,-12012,3432]
XD=[0,1,-27,225,-825,1485,-1287,429]
comb2=np.array(list(combinations(range(7),2)))
comb3=np.array(list(combinations(range(7),3)))
def comp(A,inds):
 def at(i,j):return A[inds[:,None,i],inds[None,:,j]]
 if inds.shape[1]==2:return at(0,0)*at(1,1)-at(0,1)*at(1,0)
 return (at(0,0)*(at(1,1)*at(2,2)-at(1,2)*at(2,1))
       - at(0,1)*(at(1,0)*at(2,2)-at(1,2)*at(2,0))
       + at(0,2)*(at(1,0)*at(2,1)-at(1,1)*at(2,0)))
def det(A,p):
 A=A.copy()%p
 n=len(A);res=1
 for j in range(n):
  nz=np.flatnonzero(A[j:,j])
  if not len(nz):return 0
  k=j+int(nz[0])
  if k!=j:
   A[[j,k],j:]=A[[k,j],j:]
   res=-res
  v=int(A[j,j]);res=res*v%p
  if j+1<n:
   f=A[j+1:,j]*pow(v,-1,p)%p
   A[j+1:,j+1:]=(A[j+1:,j+1:]-f[:,None]*A[j,j+1:])%p
 return res
def eval_mat(q,C,p):
 I=np.eye(len(C),dtype=np.int64);A=np.zeros_like(C)
 for a in q[::-1]:A=(A@C+a*I)%p
 return A
def flipped(q,p):
 return [sum((-1)**(j+1)*comb(i,j)*q[i] for i in range(j,8))%p for j in range(8)]
def vals(q,p):
 q=[a*pow(q[-1]%p,-1,p)%p for a in q]
 I=np.eye(7,dtype=np.int64)
 C=np.zeros((7,7),dtype=np.int64)
 for i in range(6):C[i+1,i]=1
 C[:,-1]=[-a%p for a in q[:-1]]
 I2=np.eye(len(comb2),dtype=np.int64)
 s=(comp(I+C,comb2)-comp(I-C,comb2))*pow(2,-1,p)%p
 m=comp(C,comb2)%p
 I3=np.eye(len(comb3),dtype=np.int64)
 aa,bb,cc=comp(I+C,comb3)%p,comp(I-C,comb3)%p,comp(C,comb3)%p
 s1=((aa-bb)*pow(2,-1,p)-cc)%p
 s2=((aa+bb)*pow(2,-1,p)-I3)%p
 s3=cc
 out=[]
 for cov in (False,True):
  if cov:
   PP,Q=flipped(q,p),(I-C)%p
   S,M=(2*I2-s)%p,(I2-s+m)%p
   A,B,D=(3*I3-s1)%p,(3*I3-2*s1+s2)%p,(I3-s1+s2-s3)%p
  else:
   PP,Q=q,C
   S,M=s,m
   A,B,D=s1,s2,s3
  F=det(((A@B%p)@B-9*(A@A%p)@D+18*(B@D))%p,p)
  den=(pow(PP[0],5,p)*det(eval_mat([i*PP[i]%p for i in range(1,8)],Q,p),p)
          *det(eval_mat([pow(2,7-i,p)*PP[i]%p for i in range(8)],Q,p),p))%p
  X=det((np.kron((M@S)%p,I)+np.kron((S@S-6*M)%p,Q))%p,p)*pow(den,-1,p)%p if den else None
  out.extend((X,F))
 return out
def trim(a,p):
 a=[v%p for v in a]
 while a and not a[-1]:a.pop()
 return a
def ev(a,x,p):
 y=0
 for c in reversed(a):y=(x*y+c)%p
 return y
def div(a,b,p):
 a=trim(a,p);r=[0]*max(0,len(a)-len(b)+1)
 ib=pow(b[-1],-1,p)
 while len(a)>=len(b):
  k=len(a)-len(b);u=a[-1]*ib%p;r[k]=u
  a=trim(a[:k]+[(c-u*v)%p for c,v in zip(a[k:],b)],p)
 return trim(r,p),a
def gcd(a,b,p):
 while b: a,b=b,div(a,b,p)[1]
 return [c*pow(a[-1],-1,p)%p for c in a]
def interp(points,p):
 f=[0]*len(points);b=[1]
 for x,y in points:
  k=(y-ev(f,x,p))*pow(ev(b,x,p),-1,p)%p
  for j,c in enumerate(b):f[j]=(f[j]+k*c)%p
  b=trim([-x*b[0],*[a-x*c for a,c in zip(b,b[1:])],b[-1]],p)
 return trim(f,p)
def stripped(n,p):
 l=[8,-7%p];k=0
 while True:
  q,r=div(n,l,p)
  if r:return k,n
  n=q;k+=1
def data(p):
 caps=[75,45,75,45]
 pts=[[] for _ in caps]
 for sig in range(p):
  y=8-7*sig
  if not y%p:continue
  vv=vals([a+sig*(b-a) for a,b in zip(L,XD)],p)
  for i,v in enumerate(vv):
   if v is not None and len(pts[i])<caps[i]+3:pts[i].append((sig,v*pow(y,caps[i],p)%p))
  if all(len(ps)==d+3 for ps,d in zip(pts,caps)):break
 assert all(len(ps)==d+3 for ps,d in zip(pts,caps))
 nn=[interp(ps[:d+1],p) for ps,d in zip(pts,caps)]
 assert all(all(ev(n,x,p)==y for x,y in ps) for n,ps in zip(nn,pts))
 ss=[stripped(n,p) for n in nn]
 return nn,ss
if __name__=="__main__":
 from math import isqrt
 for p in (1013,101533):
  assert all(p % j for j in range(2,isqrt(p)+1))
 p=101533
 U=[18761,42331,49697,50767,51837,59203,82773]
 assert len(set(U))==7 and all(ev(L,z,p)==0 for z in U)
 def direct(U):
  x=f=1
  for a,b,c in combinations(U,3):
   s=a+b+c;m=a*b+a*c+b*c;n=a*b*c
   f=f*(s*m*m-9*s*s*n+18*m*n)%p
   for v,w,z in ((a,b,c),(a,c,b),(b,c,a)):
    x=x*(v*w*(v+w)+(v*v-4*v*w+w*w)*z)%p
  return x,f
 test=vals(L,p)
 assert test==[*direct(U),*direct([1-x for x in U])]==[67910,85155,67910,85155]
 p=1013
 nn,ss=data(p)
 degrees=[len(n)-1 for n in nn]
 heads=[n[-1] for n in nn]
 assert degrees==[75,45,75,45] and heads==[485,294,996,869]
 assert all(st==0 for st,_ in ss)
 gd=[gcd(n,[i*a%p for i,a in enumerate(n) if i],p) for n in nn]
 gp=[gcd(nn[i],nn[j],p) for i,j in combinations(range(4),2)]
 assert gd==[[1]]*4 and gp==[[1]]*6
 print("Gauss-seven split, exterior-compound versus direct:",101533,test)
 print("Xi+, Phi+, Xi-, Phi-:",p,degrees,heads,"square-free gcds",gd,"pair gcds",gp)

# Condition only on a single vanishing three-axis norm.

from sympy import Poly,Symbol,factor_list
import warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
def iprod(a,b,p):
 if not a or not b:return []
 return trim(np.convolve(a,b)%p,p)
def isub(a,b,p):
 return trim([(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
              for i in range(max(len(a),len(b)))],p)
class Kfield:
 def __init__(self,f,p):
  self.f=f;self.p=p;self.d=d=len(f)-1
  self.R=np.zeros((2*d-1,d),dtype=np.int64)
  for j in range(2*d-1):
   a=np.asarray(div([0]*j+[1],f,p)[1],dtype=np.int64)
   self.R[j,:len(a)]=a
  self.zero=np.zeros(d,dtype=np.int64)
  self.one=self.lift(1)
 def lift(self,a):
  if isinstance(a,(int,np.integer)):
   r=self.zero.copy();r[0]=int(a)%self.p;return r
  b=div(list(map(int,a)),self.f,self.p)[1];r=self.zero.copy();r[:len(b)]=b
  return r
 def plus(self,a,b):return (a+b)%self.p
 def minus(self,a,b):return (a-b)%self.p
 def times(self,a,b):return np.convolve(a,b)@self.R%self.p
 def nz(self,a):return bool(np.any(a))
 def inv(self,a):
  r,s=self.f,trim(list(map(int,a)),self.p);t,u=[],[1]
  while s:
   q,v=div(r,s,self.p);r,s=s,v;t,u=u,isub(t,iprod(q,u,self.p),self.p)
  if len(r)!=1:raise ValueError(("not unit in K",list(a),r))
  return self.lift([z*pow(r[0],-1,self.p)%self.p for z in t])
 def scl(self,a,k):return a*(int(k)%self.p)%self.p

def ptr(a,K):
 a=list(a)
 while a and not K.nz(a[-1]):a.pop()
 return a
def pa(a,b,K):
 return ptr([K.plus(a[i] if i<len(a) else K.zero,b[i] if i<len(b) else K.zero)
             for i in range(max(len(a),len(b)))],K)
def ps(a,b,K):
 return pa(a,[K.minus(K.zero,c) for c in b],K)
def pm(a,b,K):
 if not a or not b:return []
 r=[K.zero]*(len(a)+len(b)-1)
 for i,c in enumerate(a):
  for j,d in enumerate(b):r[i+j]=K.plus(r[i+j],K.times(c,d))
 return ptr(r,K)
def pd(a,b,K):
 a=ptr(a,K);q=[K.zero]*max(0,len(a)-len(b)+1)
 hib=K.inv(b[-1])
 while len(a)>=len(b):
  k=len(a)-len(b);z=K.times(a[-1],hib);q[k]=z
  a=ptr(a[:k]+[K.minus(c,K.times(z,v)) for c,v in zip(a[k:],b)],K)
 return ptr(q,K),a
def pinv(a,b,K):
 u,v=b,ptr(a,K);r,s=[],[K.one]
 while v:
  q,w=pd(u,v,K);u,v=v,w;r,s=s,ps(r,pm(q,s,K),K)
 if len(u)!=1:raise ValueError(("not unit in K[x]/g",len(u)))
 j=K.inv(u[0])
 return pd([K.times(c,j) for c in r],b,K)[1]
def pj(a,K):return [K.zero]+[K.scl(c,pow(j+1,-1,K.p)) for j,c in enumerate(a)]
def pder(a,K):return [K.scl(v,j) for j,v in enumerate(a) if j]
class Efield:
 def __init__(self,K,g):self.K,self.g=K,g;self.zero=[];self.one=[K.one]
 def lift(self,u):return ptr([u],self.K)
 def plus(self,a,b):return pa(a,b,self.K)
 def minus(self,a,b):return ps(a,b,self.K)
 def times(self,a,b):return pd(pm(a,b,self.K),self.g,self.K)[1]
 def inv(self,a):return pinv(a,self.g,self.K)
 def nz(self,a):return bool(len(a))
 def pe(self,q,c):
  r=[]
  for v in q[::-1]:r=self.plus(self.times(r,c),[v])
  return r

def matrixval(sig,p,flip):
 l=(8-7*sig)%p
 cf=[(a+sig*(b-a))%p for a,b in zip(L,XD)]
 assert l
 cf=[a*pow(cf[-1],-1,p)%p for a in cf]
 if flip:cf=flipped(cf,p)
 A=np.zeros((7,7),dtype=np.int64)
 for i in range(6):A[i+1,i]=1
 A[:,-1]=[-a%p for a in cf[:-1]]
 I=np.eye(7,dtype=np.int64);I3=np.eye(35,dtype=np.int64)
 a,b,c=comp(I+A,comb3)%p,comp(I-A,comb3)%p,comp(A,comb3)%p
 s=((a-b)*pow(2,-1,p)-c)%p;t=((a+b)*pow(2,-1,p)-I3)%p;u=c
 return [(l*x)%p for x in (s,t,u)],(pow(l,3,p)*(((s@t%p)@t-9*(s@s%p)@u+18*t@u)%p))%p
def eigen_data(f,p,flip):
 K=Kfield(f,p);sig=K.lift([0,1])
 l=K.minus(K.lift(8),K.scl(sig,7))
 il=K.inv(l)
 mats=[matrixval(s,p,flip) for s in range(4)]
 # Coefficients of l*S_i are affine; those of l^3*Phi are cubic.
 C0,S=mats[0][0],mats[1][0]
 Sc=[np.stack((a,(b-a)%p),axis=2) for a,b in zip(C0,S)]
 C=np.zeros((35,35,4),dtype=np.int64)
 for j,(_,M) in enumerate(mats):
  t=interp([(i,int(i==j)) for i in range(4)],p)
  for i,v in enumerate(t):C[:,:,i]=(C[:,:,i]+M*v)%p
 A=np.array([[K.lift(c) for c in r] for r in C])
 echelon=[];rank=0
 for i in range(35):
  sel=next((j for j in range(rank,35) if K.nz(A[j,i])),None)
  if sel is None:continue
  A[[rank,sel],i:]=A[[sel,rank],i:]
  iv=K.inv(A[rank,i]);A[rank,i:]=np.array([K.times(e,iv) for e in A[rank,i:]])
  for j in range(rank+1,35):
   f0=A[j,i].copy()
   if not K.nz(f0):continue
   for k in range(i,35):A[j,k]=K.minus(A[j,k],K.times(f0,A[rank,k]))
  echelon.append(i);rank+=1
 assert rank==34,(flip,len(f),rank)
 free,=[i for i in range(35) if i not in echelon]
 vec=[K.zero]*35;vec[free]=K.one
 for j,i in reversed(list(enumerate(echelon))):
  v=K.zero
  for q in range(i+1,35):
   if K.nz(vec[q]) and K.nz(A[j,q]):v=K.plus(v,K.times(A[j,q],vec[q]))
  vec[i]=K.minus(K.zero,v)
 def eval_row(row):
  u=K.zero
  for a,v in zip(row,vec):
   if K.nz(v):u=K.plus(u,K.times(K.lift(a),v))
  return u
 assert not any(K.nz(eval_row(r)) for r in C)
 ss=[]
 for S in Sc:
  sl=eval_row(S[free]);ss.append(K.times(sl,il))
  assert all(not K.nz(K.minus(eval_row(r),K.times(sl,v))) for r,v in zip(S,vec))
 return K,sig,ss

def paid(f,p,flip,linear_norms=None,alias_norms=None):
 K,sig,(s1,s2,s3)=eigen_data(f,p,flip)
 cf=[K.plus(K.lift(a),K.scl(sig,b-a)) for a,b in zip(L,XD)]
 inv=K.inv(cf[-1]);cf=[K.times(a,inv) for a in cf]
 if flip:
  cf=[sumK([K.scl(cf[i],(-1)**(j+1)*comb(i,j)) for i in range(j,8)],K) for j in range(8)]
 P=[K.minus(K.zero,s3),s2,K.minus(K.zero,s1),K.one]
 h,rem=pd(cf,P,K);assert not rem and len(h)==5
 # Finite-free / guard: roots simple and actual nonzero (moving labels exclude 0,1).
 pinv(pder(cf,K),cf,K)
 K.inv(cf[0])
 K.inv(sumK(cf,K))
 if alias_norms is not None:
  value=phi_alias_norm(K,P,h)
  norm=det(np.array([K.times(value,K.lift([0]*j+[1])) for j in range(K.d)]),p)
  assert norm,(flip,K.d)
  alias_norms.append(norm)
 if linear_norms is not None:
  # Homogeneous resultant with (12*s2-3*s1^2)*Y-s1*s2; no slope inverse.
  x=K.times(s1,s2);d=K.minus(K.scl(s2,12),K.scl(K.times(s1,s1),3))
  value=h[-1];power=K.one
  for a in reversed(h[:-1]):
   power=K.times(power,d)
   value=K.plus(K.times(value,x),K.times(a,power))
  norm=det(np.array([K.times(value,K.lift([0]*j+[1])) for j in range(K.d)]),p)
  assert norm,(flip,K.d)
  linear_norms.append(norm)
 U=[K.zero]+P
 dd=pder(P,K);Rx=[K.scl(a,pow(2,-1,p)) for a in pder(pder(U,K),K)]
 u=pinv(Rx,P,K)
 p3=[K.zero]+pd(pm(pm([K.zero,K.zero,K.one],pm(dd,dd,K),K),u,K),P,K)[1]
 jp3=pj(p3,K);JU=pj(U,K);JXU=pj([K.zero]+U,K)
 iz=pinv(pd(p3,P,K)[1],P,K)
 def q(g):return pd(pm(g,iz,K),P,K)[1]
 gam,bet,LL=q(JU),q(JXU),q(jp3);assert len(gam)<=2 and len(bet)<=2
 gam=gam+[K.zero]*(2-len(gam));bet=bet+[K.zero]*(2-len(bet))
 E=Efield(K,h);c=[K.zero,K.one]
 def lift(a):return [a]
 def pe(g):return E.pe(g,c)
 alpha=[E.minus(lift(b),E.times(c,lift(v))) for b,v in zip(bet,gam)]
 # Check the externally available raw knot (0 in forward, 1 in reflection).
 E.inv(E.plus(*alpha) if flip else alpha[0])
 # And every moving knot, without ever dividing by alpha's slope.
 a=E.minus([],alpha[0]);b=alpha[1]
 aa=[E.one];bb=[E.one]
 for i in range(7):
  aa.append(E.times(aa[-1],a));bb.append(E.times(bb[-1],b))
 v=[]
 for j,k in enumerate(cf):v=E.plus(v,E.times([k],E.times(aa[j],bb[7-j])))
 E.inv(v)
 # q_c can be zero. Only the paid affine multiplier and the gap hull are inverted.
 qc=E.times(E.minus(pe(JXU),E.times(c,pe(JU))),E.inv(E.plus(alpha[0],E.times(c,alpha[1]))))
 lam=E.times(E.minus(qc,pe(p3)),E.inv(pe(U)))
 jp=E.plus(pe(jp3),E.times(lam,pe(JU)))
 lp=E.plus(pe(LL),E.times(lam,pe(gam)))
 residual=E.minus(jp,E.times(qc,lp))
 E.inv(residual)
 return len(f)-1
def sumK(v,K):
 r=K.zero
 for x in v:r=K.plus(r,x)
 return r

def conditional_phi_refunds(nn,p,one_exception=False,slot5_alias=False):
 x=Symbol('x')
 rec=[];linear=[];alias=[]
 for fl,orient in ((1,False),(3,True)):
  n=nn[fl];assert len(n)==46
  assert gcd(n,[i*a%p for i,a in enumerate(n) if i],p)==[1]
  with warnings.catch_warnings():
   warnings.simplefilter("ignore",SymPyDeprecationWarning)
   fac=[([int(k)%p for k in f.all_coeffs()[::-1]],e)
        for f,e in factor_list(Poly.from_list(n[::-1],x,modulus=p))[1]]
  product=[1];degrees=[];norms=[] if one_exception else None
  alias_norms=[] if slot5_alias else None
  for f,e in fac:
   assert e==1 and f[-1]==1
   product=[int(v) for v in iprod(product,f,p)]
   degrees.append(paid(f,p,orient,norms,alias_norms))
  if norms is not None:linear.append(prod(norms)%p)
  if alias_norms is not None:alias.append(prod(alias_norms)%p)
  assert product==[a*pow(n[-1],-1,p)%p for a in n]
  rec.append(degrees)
 assert rec==[[1,5,13,26],[1,44]]
 print("Phi residual whole-cut fourth refunds:",p,rec,[4*sum(a) for a in rec])
 return linear,alias

# Condition only on the unique vanishing one-cubic typed role.

from random import Random
def pg(a,b,K):
 while b:a,b=b,pd(a,b,K)[1]
 return [K.times(c,K.inv(a[-1])) for c in a]
def prem(a,b,K):
 return pd(a,b,K)[1]
def ppow(a,n,F,K):
 a=prem(a,F,K)
 r=[K.one]
 while n:
  if n&1:r=prem(pm(r,a,K),F,K)
  n//=2
  if n:a=prem(pm(a,a,K),F,K)
 return r
def low_degree_factors(F,q,K):
 X=[K.zero,K.one]
 F1=pg(F,ps(ppow(X,q,F,K),X,K),K)
 F2=pg(F,ps(ppow(ppow(X,q,F,K),q,F,K),X,K),K)
 Q,rem=pd(F2,F1,K);assert not rem
 rng=Random(40037)
 def split(A,d,n):
  if len(A)==1:return []
  if len(A)==d+1:return [A]
  for k in range(32):
   u=K.lift([rng.randrange(K.p) for _ in range(K.d)])
   C=pg(A,ps(ppow([u,K.one],n,A,K),[K.one],K),K)
   if 1<len(C)<len(A):
    B,rem=pd(A,C,K);assert not rem
    return split(B,d,n)+split(C,d,n)
  raise ValueError(("no split",d,len(A)))
 A,B=split(F1,1,(q-1)//2),split(Q,2,(q*q-1)//2)
 for L,target in ((A,F1),(B,Q)):
  product=[K.one]
  for g in L:product=pm(product,g,K)
  assert len(product)==len(target) and all(not K.nz(K.minus(a,b)) for a,b in zip(product,target))
 return A,B
def xi_residue_data(f,p,flip):
 K=Kfield(f,p);sig=K.lift([0,1])
 cf=[K.plus(K.lift(a),K.scl(sig,b-a)) for a,b in zip(L,XD)]
 inv=K.inv(cf[-1]);cf=[K.times(a,inv) for a in cf]
 if flip:
  cf=[sumK([K.scl(cf[i],(-1)**(j+1)*comb(i,j)) for i in range(j,8)],K) for j in range(8)]
 K.inv(cf[0]);K.inv(sumK(cf,K));pinv(pder(cf,K),cf,K)
 pinv([K.scl(c,pow(2,-j,p)) if j else c for j,c in enumerate(cf)],cf,K)
 F1,F2=low_degree_factors(cf,p**K.d,K)
 F2.extend(pm(u,v,K) for u,v in combinations(F1,2))
 def neg(t):return K.minus(K.zero,t)
 roles=[]
 for F in F1:
  x=neg(F[0]);assert len(F)==2
  for R in F2:
   if not prem(R,F,K):continue
   s=neg(R[1]);m=R[0]
   if not K.nz(K.plus(K.times(m,s),K.times(K.minus(K.times(s,s),K.scl(m,6)),x))):
    roles.append((x,s,m,F,R))
 assert len(roles)==1,(flip,K.d,len(roles))
 return K,cf,roles[0]

class Quad:
 def __init__(self,B,s,m):
  self.B,self.s,self.m=B,s,m
  self.zero,self.one,self.gen=[B.zero,B.zero],[B.one,B.zero],[B.zero,B.one]
 def lift(self,a):return [a,self.B.zero]
 def plus(self,a,b):
  B=self.B;return [B.plus(x,y) for x,y in zip(a,b)]
 def minus(self,a,b):
  B=self.B;return [B.minus(x,y) for x,y in zip(a,b)]
 def times(self,a,b):
  B=self.B; t=B.times(a[1],b[1])
  return [B.minus(B.times(a[0],b[0]),B.times(self.m,t)),
          B.plus(B.plus(B.times(a[0],b[1]),B.times(a[1],b[0])),B.times(self.s,t))]
 def inv(self,a):
  B=self.B
  n=B.plus(B.plus(B.times(a[0],a[0]),B.times(self.s,B.times(a[0],a[1]))),B.times(self.m,B.times(a[1],a[1])))
  iv=B.inv(n)
  return [B.times(iv,B.plus(a[0],B.times(self.s,a[1]))),B.minus(B.zero,B.times(iv,a[1]))]

def conditioned_fifth_axis(K,E,s,m,x,y,old_pols,p,flip,exterior=None,theta_pair=None):
 B=Quad(E,E.lift(s),E.lift(m))
 def bl(c):return B.lift(E.lift(c))
 def old(c):
  return [E.lift(c[i]) if i<len(c) else E.zero for i in range(2)]
 def ev(P,x,G):
  z=G.zero
  for a in P[::-1]:z=G.plus(G.times(z,x),a)
  return z
 aQ,aJQ,aP,aJP,ak,aM=([old(c) for c in P] for P in old_pols)
 by=B.lift(y)
 Qy,JQy,Py,JPy,ky,My=[ev(P,by,B) for P in (aQ,aJQ,aP,aJP,ak,aM)]
 ik=B.inv(ky)
 Sy=B.times(ik,B.minus(B.plus(JQy,B.times(ky,Py)),B.times(Qy,My)))
 My=B.times(ik,B.minus(B.times(JQy,Py),B.times(Qy,JPy)))
 H=Quad(B,Sy,My)
 def neg(a):return H.minus(H.zero,a)
 def add(A,B,sgn=1):
  r=A+[H.zero]*max(0,len(B)-len(A))
  for i,x in enumerate(B):r[i]=(H.plus if sgn==1 else H.minus)(r[i],x)
  return r
 def sc(A,b):return [H.times(a,b) for a in A]
 def mul(A,B):
  r=[H.zero]*(len(A)+len(B)-1)
  for i,a in enumerate(A):
   for j,b in enumerate(B):r[i+j]=H.plus(r[i+j],H.times(a,b))
  return r
 def jh(P):
  return [H.zero]+[H.times(H.lift(bl(K.lift(pow(i+1,-1,p)))),c) for i,c in enumerate(P)]
 def evalp(P,x):return ev(P,x,H)
 def interp(T,R):
  out=[]
  for i,d in enumerate(T):
   b=[H.one]
   for j,t in enumerate(T):
    if i!=j:b=mul(b,[neg(t),H.one])
   out=add(out,sc(b,H.times(R[i],H.inv(evalp(b,d)))))
  return out
 def mod(A,F):
  a=A.copy()
  for j in range(len(a)-1,len(F)-2,-1):
   for i,b in enumerate(F[:-1]):
    t=j-len(F)+1+i;a[t]=H.minus(a[t],H.times(a[j],b))
  return a[:len(F)-1]+[H.zero]*max(0,len(F)-1-len(A))
 def norm3(P,F):
  aa=mod(P,F)
  a,b,c=(mod([H.zero]*i+aa,F) for i in range(3))
  def sub(x,y):return H.minus(x,y)
  def t(x,y):return H.times(x,y)
  u=t(a[0],sub(t(b[1],c[2]),t(b[2],c[1])))
  v=t(b[0],sub(t(a[1],c[2]),t(a[2],c[1])))
  w=t(c[0],sub(t(a[1],b[2]),t(a[2],b[1])))
  return H.plus(H.minus(u,v),w)
 Q,JQ,P3,JP3,k4,M3=([H.lift(c) for c in P] for P in (aQ,aJQ,aP,aJP,ak,aM))
 y=H.lift(by);v=H.lift(B.gen);w=H.minus(H.lift(bl(s)),v);x=H.lift(bl(x))
 eta=H.times(H.minus(H.gen,H.lift(Py)),H.lift(B.inv(Qy)))
 P4=add(P3,sc(Q,eta));JP4=jh(P4);M4=add(M3,sc(k4,eta))
 Q5=mul(Q,[neg(y),H.one]);JQ5=jh(Q5)
 R=[v,w,x,y]
 # eval y is exactly the new variable, checked earlier by the monic construction.
 iz=[H.inv(evalp(P4,t)) for t in R]
 # The monic cubic of possible fifth distinct passives above actual y.
 h4=E.g[:]
 f=[E.zero,E.zero,E.zero,E.one]
 for j in (2,1,0):f[j]=E.plus(E.lift(h4[j+1]),E.times([K.zero,K.one],f[j+1]))
 f=[H.lift(B.lift(c)) for c in f]
 if exterior is not None:
  assert flip
  # M4 kills raw/repeated candidates at every proper clock and at
  # reflected exterior 1. The actual next seeded passive is new.
  def norm2(a,G):
   F=G.B
   return F.plus(F.plus(F.times(a[0],a[0]),F.times(G.s,F.times(a[0],a[1]))),F.times(G.m,F.times(a[1],a[1])))
  C=np.zeros((K.d,K.d),dtype=np.int64)
  for j in range(K.d-1):C[j+1,j]=1
  C[:,-1]=[-a%p for a in K.f[:-1]]
  def scalar_norm(a):
   H.inv(a)
   c=extension_norm(norm2(norm2(a,H),B),E.g,K)
   return int(det(eval_mat(c,C,p),p))
  guards=[scalar_norm(evalp(M4,r)) for r in R+[H.one]]
  guards += [scalar_norm(norm3(P,f)) for P in (M4,JP4,add(mul(M4,P4),JP4,sgn=-1))]
  # At beta=1, (r-1) JQ5(r)/z_r must be cubic at five real reads.
  L=interp(R,[H.times(H.times(H.minus(r,H.one),evalp(JQ5,r)),iv) for r,iv in zip(R,iz)])
  G=add(mul(mul([neg(H.one),H.one],JQ5),M4),mul(L,JP4),sgn=-1)
  exterior.append([*guards,scalar_norm(norm3(G,f))])
  if theta_pair is not None:
   # Clear the common denominator of the cyclic/pole cofactor at r.
   L0=interp(R,[H.times(evalp(JQ5,r),iv) for r,iv in zip(R,iz)])
   PR=[H.one]
   for r in R:PR=mul(PR,[neg(r),H.one])
   G0=add(mul(JQ5,M4),mul(L0,JP4),sgn=-1)
   D=mul(JP4,PR)
   def le(r):return add(mul([r,neg(H.one)],G0),sc(D,L0[3]),sgn=-1)
   # Rodrigues coefficients for the degree-six Jacobi polynomial for X dX.
   jac=[H.lift(bl(K.lift((-1)**(6-k)*comb(6,k)*comb(7+k,6)%p))) for k in range(7)]
   X,Y=H.minus(H.one,v),H.minus(H.one,w)
   def mult(*rr):
    a=H.one
    for r in rr:a=H.times(a,r)
    return a
   a=mult(X,X,X,X,H.minus(X,H.plus(Y,Y)),w,evalp(jac,w),evalp(P4,v))
   b=mult(Y,Y,Y,Y,H.minus(H.plus(X,X),Y),v,evalp(jac,v),evalp(P4,w))
   theta_pair.append(scalar_norm(norm3(add(sc(le(w),a),sc(le(v),b)),f)))
  return
 for i,t in enumerate(R):
  others=[j for j in range(4) if j!=i]
  nodes=[R[j] for j in others]
  KS=interp(nodes,[H.times(evalp(JQ5,R[j]),iz[j]) for j in others])
  for c in R+([H.zero,H.one] if flip else [H.zero]):
   H.inv(evalp(KS,c))
  H.inv(norm3(KS,f))
  g=add(mul(KS,JP4),mul(M4,JQ5),sgn=-1)
  H.inv(evalp(g,t))
  H.inv(norm3(g,f))
  H.inv(norm3(add(mul(M4,P4),JP4,sgn=-1),f))

def residual_xi_data(f,p,flip,sixth_visible=False,exterior=None,theta_pair=None):
 K,cf,(x,s,m,F,R)=xi_residue_data(f,p,flip)
 T=pm(F,R,K);h,rem=pd(cf,T,K);assert not rem and len(h)==5
 def neg(t):return K.minus(K.zero,t)
 # Everything is scaled by a=u(u-v).  k/a=(v-2w)/2 and D/a carry the ordering.
 # The coefficient guards involving (v,w) are computed on their monic quadratic
 # R, also valid when R splits and the two orientations are distinct.
 H=Efield(K,R)
 def l(a):return [a]
 v=[K.zero,K.one]
 w=H.minus(l(s),v)
 el=H.minus(v,H.times(l(K.lift(2)),w))
 r=H.minus(H.times(l(K.lift(2)),v),w)
 k=H.times(l(K.lift(pow(2,-1,p))),el)
 k_inv=H.inv(k);r_inv=H.inv(r)
 def hj(P):return [H.zero]+[H.times(l(K.lift(pow(i+1,-1,p))),t) for i,t in enumerate(P)]
 def hmul(A,B):
  r=[H.zero]*(len(A)+len(B)-1)
  for i,a in enumerate(A):
   for j,b in enumerate(B):r[i+j]=H.plus(r[i+j],H.times(a,b))
  return r
 def hplus(A,B,sgn=1):
  r=A+[H.zero]*max(0,len(B)-len(A))
  for i,b in enumerate(B):r[i]=H.plus(r[i],b) if sgn==1 else H.minus(r[i],b)
  return r
 def hsc(A,c):return [H.times(a,c) for a in A]
 def he(A,t):
  z=H.zero
  for b in A[::-1]:z=H.plus(H.times(z,t),b)
  return z
 q=[H.zero]+[l(c) for c in R]
 Q=hmul(q,[l(neg(x)),H.one])
 JQ=hj(Q)
 Jq=hj(q)
 ms=K.times(m,s);ss=K.times(s,s)
 D=hsc([l(ms),l(K.minus(K.scl(ss,4),K.scl(m,21)))],
        H.times(l(K.lift(-pow(10,-1,p))),r_inv))
 k4=hplus(D,hsc([l(neg(x)),H.one],k))
 # Nonzero at physical x, nonzero on every actual strict numerical clock.
 H.inv(he(k4,l(x)))
 H.inv(he(k4,H.one if flip else H.zero))
 a=H.minus(H.zero,k4[0]);b=k4[1]
 aa=[H.one];bb=[H.one]
 for j in range(7):aa.append(H.times(aa[-1],a));bb.append(H.times(bb[-1],b))
 u=H.zero
 for j,c in enumerate(cf):u=H.plus(u,H.times(l(c),H.times(aa[j],bb[7-j])))
 H.inv(u)
 z=H.times(he(Jq,l(x)),k_inv);H.inv(z)
 # Scaled anchored cubic matches strict passive Z after the real third passive.
 P=hsc([H.zero,l(ms),l(K.minus(K.scl(m,3),ss))],
       H.inv(H.times(l(K.lift(6)),el)))
 lam=H.times(H.minus(z,he(P,l(x))),H.inv(he(q,l(x))))
 P3=hplus(P,hsc(q,lam));JP3=hj(P3)
 # At first fourth seeded passive c, Z(c)=0 would give both the
 # Q and the P3 current-diagonal formulas.  Test their cross product.
 res=hplus(hmul(JQ,P3),hmul(Q,JP3),sgn=-1)
 # Transfer coefficients of a quadratic-valued polynomial into
 # K[c]/h and invert there over the full (possibly split) pair algebra.
 E=Efield(K,h); y=[K.zero,K.one]
 r0=E.pe([a[0] if a else K.zero for a in res],y)
 r1=E.pe([a[1] if len(a)>1 else K.zero for a in res],y)
 s0=E.lift(s);m0=E.lift(m)
 norm=E.plus(E.plus(E.times(r0,r0),E.times(s0,E.times(r0,r1))),E.times(m0,E.times(r1,r1)))
 E.inv(norm)
 if sixth_visible or exterior is not None:
  # If the true sixth-only local e is zero at all four,
  # Delta(XQ)/z is quadratic and both true diagonal comparisons are available.
  def jx(P):
   return hj([H.zero]+P)
  def hprod(A):
   x=[H.one]
   for a in A:x=hmul(x,a)
   return x
  def hi(nodes,values):
   out=[]
   for ix,node in enumerate(nodes):
    other=[a for j,a in enumerate(nodes) if j!=ix]
    basis=hprod([[H.minus(H.zero,a),H.one] for a in other])
    d=he(basis,node)
    out=hplus(out,hsc(basis,H.times(values[ix],H.inv(d))))
   return out
  T=[v,w,l(x)]
  JXQ=jx(Q)
  kr=hi(T,[H.times(he(JXQ,t),H.inv(he(P3,t))) for t in T])
  d4=hplus(kr,[H.zero]+k4,sgn=-1)
  b4=hplus(JXQ,[H.zero]+JQ,sgn=-1)
  M=hsc([l(K.minus(K.times(ss,s),K.scl(ms,3))),
        l(K.scl(K.minus(ss,K.scl(m,6)),3))],
        H.inv(H.times(l(K.lift(6)),H.times(el,r))))
  M3=hplus(M,[H.times(lam,k)])
  a1=hplus(hmul(JQ,d4),hmul(k4,b4),sgn=-1)
  a2=hplus(b4,hmul(P3,d4),sgn=-1)
  a3=hplus(hmul(M3,b4),hmul(JP3,d4),sgn=-1)
  zz=hplus(hmul(a1,a2),hmul(hmul(Q,d4),a3),sgn=-1)
  r0=E.pe([a[0] if a else K.zero for a in zz],y)
  r1=E.pe([a[1] if len(a)>1 else K.zero for a in zz],y)
  norm=E.plus(E.plus(E.times(r0,r0),E.times(s0,E.times(r0,r1))),E.times(m0,E.times(r1,r1)))
  E.inv(norm)
  conditioned_fifth_axis(K,E,s,m,x,y,(Q,JQ,P3,JP3,k4,M3),p,flip,exterior,theta_pair)
 return K.d
def conditional_xi_reads(nn,p,sixth_visible=False,exterior_pole=False,theta_probe=False):
 z=Symbol("z");assert not theta_probe or exterior_pole
 rec=[];exterior=[] if exterior_pole else None;theta_pair=[] if theta_probe else None
 for flip in (False,True):
  n=nn[2*flip]
  assert len(n)==76 and gcd(n,[i*a%p for i,a in enumerate(n) if i],p)==[1]
  with warnings.catch_warnings():
   warnings.simplefilter("ignore",SymPyDeprecationWarning)
   fac=[([int(k)%p for k in f.all_coeffs()[::-1]],e)
        for f,e in factor_list(Poly.from_list(n[::-1],z,modulus=p))[1]]
  product=[1];degrees=[]
  for f,e in fac:
   assert e==1 and f[-1]==1
   product=[int(v) for v in iprod(product,f,p)]
   degrees.append(residual_xi_data(f,p,flip,sixth_visible,exterior if flip else None,theta_pair if flip else None))
  assert product==[a*pow(n[-1],-1,p)%p for a in n]
  rec.append(degrees)
 assert rec==[[1,1,6,9,9,10,12,27],[5,8,8,18,36]]
 print("Xi residual third and fourth typed reads:",p,rec,[8*sum(a) for a in rec])
 if sixth_visible:
  print("Xi high-eight rank-three exclusion:",p,
        [8*sum(a) for a in rec],[64*sum(a) for a in rec],[192*sum(a) for a in rec])
 if exterior_pole:
  assert exterior==[[114,114,329,631,292,520,673,832,478],
                    [136,136,444,155,955,788,36,229,385],
                    [445,445,814,678,942,853,24,559,638],
                    [305,305,896,831,878,449,368,259,684],
                    [114,114,281,438,992,49,942,678,138]]
  n=sum(rec[1])
  print("Xi reverse exterior pole and chronological fifth guard:",p,rec[1],[16*n,48*n],exterior)
 if theta_probe:
  # Swapping forward roles negates the guard; the norm covers both reverse orders.
  assert theta_pair==[988,751,969,784,576]
  print("Xi reverse exterior same-first-pair theta ratio:",p,rec[1],48*sum(rec[1]),theta_pair)

# Slot-five third-passive alias: the same elected Phi triple and fourth quartic.
def extension_norm(a,h,B):
 from itertools import permutations
 n=len(h)-1
 A=[prem([B.zero]*j+a,h,B) for j in range(n)]
 A=[r+[B.zero]*(n-len(r)) for r in A]
 s=B.zero
 for v in permutations(range(n)):
  a=B.one
  for i,j in enumerate(v):a=B.times(a,A[i][j])
  s=(B.minus if sum(v[i]>v[j] for i in range(n) for j in range(i+1,n))%2 else B.plus)(s,a)
 return s

def slot5_alias_contact_norm(T,p,h,s,m,t,scalar):
 class Pair(Quad):
  def nz(self,a):return any(self.B.nz(c) for c in a)
 V=Pair(T,s,m)
 v=V.gen;w=V.minus(V.lift(s),v);t=V.lift(t)
 def ck(n):return V.lift(scalar(n))
 def neg(n):return V.minus(V.zero,n)
 def pr(*aa):
  r=V.one
  for a in aa:r=V.times(r,a)
  return r
 def scl(a,n):return V.times(a,ck(n))
 def sc(A,a):return [V.times(c,a) for c in A]
 def add(A,B):return pa(A,B,V)
 def sub(A,B):return ps(A,B,V)
 def mul(A,B):return pm(A,B,V)
 def ev(A,a):
  b=V.zero
  for c in reversed(A):b=V.plus(V.times(b,a),c)
  return b
 def J(A):return [V.zero]+[scl(c,pow(i+1,-1,p)) for i,c in enumerate(A)]
 def fit(values):
  A=[]
  for x,z,other in zip((v,w,t),values,((w,t),(v,t),(v,w))):
   a,b=other
   A=add(A,sc(mul([neg(a),V.one],[neg(b),V.one]),pr(z,V.inv(pr(V.minus(x,a),V.minus(x,b))))))
  return A
 s=V.plus(v,w);m=pr(v,w);ss=pr(s,s);l=V.minus(v,scl(w,2));r=V.minus(scl(v,2),w)
 R=[m,neg(s),V.one];q=[V.zero]+R
 D=sc([pr(m,s),V.minus(scl(ss,4),scl(m,21))],scl(V.inv(r),-pow(10,-1,p)))
 k=scl(l,pow(2,-1,p))
 B=sub(J([V.zero]+q),[V.zero]+J(q))
 P0=sc([V.zero,pr(m,s),V.minus(scl(m,3),ss)],scl(V.inv(l),pow(6,-1,p)))
 M=sc([V.minus(pr(s,s,s),scl(pr(s,m),3)),scl(V.minus(ss,scl(m,6)),3)],
      scl(V.inv(pr(l,r)),pow(6,-1,p)))
 zv=scl(pr(v,v,v),-pow(6,-1,p));zw=scl(pr(w,w,w,r,V.inv(l)),pow(6,-1,p))
 zt=pr(ev(B,t),V.inv(ev(D,t)))
 mu=pr(V.minus(zt,ev(P0,t)),V.inv(ev(q,t)))
 P=add(P0,sc(q,mu));M3=add(M,[pr(mu,k)]);JP=J(P);JXP=J([V.zero]+P)
 Pi=V.minus(pr(ev(M3,t),zt),ev(JP,t));tau=pr(Pi,V.inv(ev(R,t)),V.inv(zt))
 Q=mul([neg(t),V.one],q);k4=add(D,[neg(pr(t,k)),k]);JQ=J(Q);JXQ=J([V.zero]+Q)
 invz=list(map(V.inv,(zv,zw,zt)))
 M4=fit([pr(V.plus(ev(JXP,x),pr(t,Pi) if i==2 else V.zero),u) for i,(x,u) in enumerate(zip((v,w,t),invz))])
 D5=sub(fit([pr(ev(JXQ,x),u) for x,u in zip((v,w,t),invz)]),[V.zero]+k4)
 B5=sub(JXQ,[V.zero]+JQ)
 U=sub(sub(M4,[V.zero]+M3),sc(mul([t,neg(V.one)],R),tau))
 F=sub(mul(U,B5),mul(sub(JXP,[V.zero]+JP),D5))
 h=[V.lift(a) for a in h]
 a,b=extension_norm(prem(F,h,V),h,V)
 s,m=V.s,V.m
 z=T.plus(T.plus(T.times(a,a),T.times(s,T.times(a,b))),T.times(m,T.times(b,b)))
 return z

def phi_alias_norm(K,pt,h):
 # Choose the marked t in the elected unordered Phi triple.
 T=Efield(K,pt);t=[K.zero,K.one]
 s=T.minus(T.lift(K.minus(K.zero,pt[2])),t)
 m=T.minus(T.lift(pt[1]),T.times(t,s))
 z=slot5_alias_contact_norm(T,K.p,[T.lift(a) for a in h],s,m,t,lambda n:T.lift(K.lift(n)))
 return extension_norm(z,pt,K)

def slot5_alias_jacobi(p):
 # Exact clock ratios r,1-r on the determined Jacobi quadratic.
 c=pow(5,-1,p)
 assert pow(c,(p-1)//2,p)==p-1
 K=Kfield([c,-1,1],p);r=K.lift([0,1])
 def scaled(f,u):
  out=[];power=K.one
  for a in f:
   out.append(K.scl(power,a));power=K.times(power,u)
  return out
 ds=[]
 for flip in (False,True):
  l,q=(flipped(L,p),flipped(XD,p)) if flip else (L,XD)
  A,B=map(lambda f:scaled(f,K.one),(l,q))
  cross=[]
  for z in (r,K.minus(K.one,r)):
   g=ps(pm(A,scaled(q,z),K),pm(B,scaled(l,z),K),K)
   assert len(g)==14 and not K.nz(g[0])
   cross.append(g[1:]) # Deflate only the common scale factor X.
  assert len(pg(*cross,K))==1
  ds.append([len(f)-1 for f in cross])
 print("Slot-five alias fixed Jacobi ratio:",p,ds,"gcd degrees [0, 0]")


# Theta(v,w;t) in the commuting pair-sum/product and tagged-root operators.
THETA=[[(1125,1,4),(-250,3,3)], [(-10125,0,4),(2925,2,3),(-165,4,2)],
       [(8100,1,3),(-2790,3,2),(231,5,1)], [(-3375,0,3),(-135,2,2),(378,4,1),(-43,6,0)],
       [(810,1,2),(-297,3,1),(27,5,0)]]

def theta_values(poly,p,flip=False):
 a=[c*pow(poly[-1]%p,-1,p)%p for c in poly]
 C=np.zeros((7,7),dtype=np.int64)
 for i in range(6):C[i+1,i]=1
 C[:,-1]=[-c%p for c in a[:-1]]
 I=np.eye(7,dtype=np.int64)
 if flip:C=(I-C)%p;a=flipped(a,p)
 cp=[I,C]
 for i in range(2,10):cp.append(cp[-1]@C%p)
 # Remove both unwanted tags from each pair by the full ordered pair determinant.
 diag=(-sum(d*np.kron(cp[9-i],cp[i]) for i,d in enumerate([16,-189,879,-2007,2280,-1152,227])))%p
 dx=det(diag,p)
 if not dx:return None
 self_pairs=pow(-54,7,p)*pow(-a[0],9,p)%p
 S=(comp(I+C,comb2)-comp(I-C,comb2))*pow(2,-1,p)%p
 M=comp(C,comb2)%p
 sp=[np.eye(21,dtype=np.int64),S];mp=[sp[0],M]
 for i in range(2,7):sp.append(sp[-1]@S%p)
 for i in range(2,5):mp.append(mp[-1]@M%p)
 coeff=[sum(d*(sp[j]@mp[k]%p) for d,j,k in row)%p for row in THETA]
 W=sum(np.kron(d,cp[i])%p for i,d in enumerate(coeff))%p
 return det(W,p)*self_pairs*pow(dx,-1,p)%p

def theta_norm(p,flip):
 pts=[]
 for s in range(p):
  ell=8-7*s
  if not ell%p:continue
  a=theta_values([a+(b-a)*s for a,b in zip(L,XD)],p,flip)
  if a is not None:pts.append((s,a*pow(ell,240,p)%p))
  if len(pts)==243:break
 assert len(pts)==243
 f=interp(pts[:241],p)
 assert all(ev(f,x,p)==y for x,y in pts)
 return f

# Genuine K-Frobenius on polynomial residue, aggregated before reducing in K.
def theta_linear_quadratic(F,K):
 def powk(a,n):
  q=K.one
  while n:
   if n&1:q=K.times(q,a)
   n>>=1
   if n:a=K.times(a,a)
  return q
 d,p=K.d,K.p
 f=powk(K.lift([0,1]),p)
 kp=[K.one]
 for j in range(1,d):kp.append(K.times(kp[-1],f))
 kp=np.array(kp)
 X=[K.zero,K.one]
 def frobenius(A):
  m=len(A)-1
  g=ppow(X,p,A,K);powers=[[K.one]]
  for j in range(1,m):powers.append(prem(pm(powers[-1],g,K),A,K))
  def apply(a):
   b=np.array(a)@kp%p if a else []
   c=np.zeros((m,2*d-1),dtype=np.int64)
   for row,x in zip(powers,b):
    if not K.nz(x):continue
    for i,y in enumerate(row):
     if K.nz(y):c[i]+=np.convolve(x,y)
   return ptr(c@K.R%p,K)
  return apply
 FF=frobenius(F)
 Xq=X
 for _ in range(d):Xq=FF(Xq)
 Xqq=Xq
 for _ in range(d):Xqq=FF(Xqq)
 F1=pg(F,ps(Xq,X,K),K)
 F2=pg(F,ps(Xqq,X,K),K)
 Q,rem=pd(F2,F1,K);assert not rem
 rng=Random(40037)
 def split(A,m):
  if len(A)==1:return []
  if len(A)==m+1:return [A]
  ff=frobenius(A)
  for i in range(32):
   u=K.lift([rng.randrange(p) for _ in range(d)])
   x=ppow([u,K.one],(p-1)//2,A,K);w=[K.one]
   for _ in range(m*d):
    w=prem(pm(w,x,K),A,K)
    x=ff(x)
   g=pg(A,ps(w,[K.one],K),K)
   if 1<len(g)<len(A):
    h,rr=pd(A,g,K);assert not rr
    return split(g,m)+split(h,m)
  raise ValueError(("Theta split exhausted",m,len(A)))
 A,B=split(F1,1),split(Q,2)
 for L,target in ((A,F1),(B,Q)):
  product=[K.one]
  for g in L:product=pm(product,g,K)
  assert len(product)==len(target) and all(not K.nz(K.minus(a,b)) for a,b in zip(product,target))
 return A,B

def theta_elected_data(f,p,flip):
 K=Kfield(f,p);sig=K.lift([0,1])
 cf=[K.plus(K.lift(a),K.scl(sig,b-a)) for a,b in zip(L,XD)]
 ki=K.inv(cf[-1]);cf=[K.times(a,ki) for a in cf]
 if flip:
  cf=[sumK([K.scl(cf[i],(-1)**(j+1)*comb(i,j)) for i in range(j,8)],K) for j in range(8)]
 K.inv(cf[0]);K.inv(sumK(cf,K));pinv(pder(cf,K),cf,K)
 F1,F2=theta_linear_quadratic(cf,K)
 F2+= [pm(a,b,K) for a,b in combinations(F1,2)]
 zeros=[]
 for F in F1:
  t=K.scl(F[0],-1)
  for P in F2:
   if not prem(P,F,K):continue
   s,m=K.scl(P[1],-1),P[0]
   sp=[K.one,s]
   mp=[K.one,m]
   for j in range(2,7):sp.append(K.times(sp[-1],s))
   for j in range(2,5):mp.append(K.times(mp[-1],m))
   a=K.zero
   for row in reversed(THETA):
    b=sumK([K.scl(K.times(sp[i],mp[j]),d) for d,i,j in row],K)
    a=K.plus(K.times(a,t),b)
   if not K.nz(a):zeros.append((s,m,t,F,P))
 assert len(zeros)==1,(flip,K.d,len(zeros))
 s,m,t,F,P=zeros[0]
 H,r=pd(cf,pm(F,P,K),K);assert not r and len(H)==5
 val=slot5_alias_contact_norm(K,p,H,s,m,t,K.lift)
 norm=det(np.array([K.times(val,K.lift([0]*j+[1])) for j in range(K.d)]),p)
 assert norm,(flip,K.d)
 return norm

def slot5_alias_theta(p):
 # Independent exact split comparison, skipping neither a pair nor a tag.
 U=[18761,42331,49697,50767,51837,59203,82773];p0=101533
 assert all(ev(L,x,p0)==0 for x in U)
 for flip,V in enumerate((U,[1-x for x in U])):
  z=1
  for v,w in combinations(V,2):
   s=(v+w)%p0;m=v*w%p0
   coeff=[sum(d*pow(s,j,p0)*pow(m,k,p0) for d,j,k in row)%p0 for row in THETA]
   for t in V:
    if t not in (v,w):z=z*ev(coeff,t,p0)%p0
  assert theta_values(L,p0,flip)==z==1136
 x=Symbol("s");deg=[];head=[];rows=[];norms=[]
 for flip in (False,True):
  n=theta_norm(p,flip);deg.append(len(n)-1);head.append(n[-1])
  assert len(n)==241 and stripped(n,p)[0]==0
  assert gcd(n,[i*a%p for i,a in enumerate(n) if i],p)==[1]
  with warnings.catch_warnings():
   warnings.simplefilter("ignore",SymPyDeprecationWarning)
   fac=[([int(k)%p for k in g.all_coeffs()[::-1]],e)
        for g,e in factor_list(Poly.from_list(n[::-1],x,modulus=p))[1]]
  product=[1];norm=1;ds=[]
  for f,e in fac:
   assert e==1 and f[-1]==1
   product=[int(a) for a in iprod(product,f,p)]
   norm=norm*theta_elected_data(f,p,flip)%p;ds.append(len(f)-1)
  assert product==[g*pow(n[-1],-1,p)%p for g in n]
  rows.append(ds);norms.append(norm)
 assert deg==[240,240] and head==[1006,501]
 assert rows==[[1,1,5,6,29,198],[2,21,50,64,103]] and norms==[544,135]
 print("Theta residual slot-five third-alias guard:",p,deg,head,rows,[1920,1920],norms)

if __name__=="__main__":
 import sys
 opt=sys.argv[1:]
 assert opt in ([],["--eight-rank-three"],["--one-exception"],["--slot5-alias-phi"],["--slot5-alias-jacobi"],["--slot5-alias-theta"],["--reverse-exterior-pole"],["--reverse-exterior-theta-pair"])
 linear,alias=conditional_phi_refunds(nn,p,opt==["--one-exception"],opt==["--slot5-alias-phi"])
 conditional_xi_reads(nn,p,opt==["--eight-rank-three"],opt in (["--reverse-exterior-pole"],["--reverse-exterior-theta-pair"]),opt==["--reverse-exterior-theta-pair"])
 if linear:
  assert linear==[199,557]
  print("Phi residual one-exception fourth linear guard:",p,[180,180],linear)
 if alias:
  assert alias==[840,110]
  print("Phi residual slot-five third-alias guard:",p,[1080,1080],alias)
 if opt==["--slot5-alias-jacobi"]:slot5_alias_jacobi(p)
 if opt==["--slot5-alias-theta"]:slot5_alias_theta(p)
