#!/usr/bin/env python3
"""Four small unpinned DIRK14 clock norms; all arrays are exact int64."""
from itertools import combinations
from math import comb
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

def paid(f,p,flip):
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

def conditional_phi_refunds(nn,p):
 x=Symbol('x')
 rec=[]
 for fl,orient in ((1,False),(3,True)):
  n=nn[fl];assert len(n)==46
  assert gcd(n,[i*a%p for i,a in enumerate(n) if i],p)==[1]
  with warnings.catch_warnings():
   warnings.simplefilter("ignore",SymPyDeprecationWarning)
   fac=[([int(k)%p for k in f.all_coeffs()[::-1]],e)
        for f,e in factor_list(Poly.from_list(n[::-1],x,modulus=p))[1]]
  product=[1];degrees=[]
  for f,e in fac:
   assert e==1 and f[-1]==1
   product=[int(v) for v in iprod(product,f,p)]
   degrees.append(paid(f,p,orient))
  assert product==[a*pow(n[-1],-1,p)%p for a in n]
  rec.append(degrees)
 assert rec==[[1,5,13,26],[1,44]]
 print("Phi residual whole-cut fourth refunds:",p,rec,[4*sum(a) for a in rec])

if __name__=="__main__":
 conditional_phi_refunds(nn,p)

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
def residual_xi_data(f,p,flip):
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
 return K.d
def conditional_xi_reads(nn,p):
 z=Symbol("z")
 rec=[]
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
   degrees.append(residual_xi_data(f,p,flip))
  assert product==[a*pow(n[-1],-1,p)%p for a in n]
  rec.append(degrees)
 assert rec==[[1,1,6,9,9,10,12,27],[5,8,8,18,36]]
 print("Xi residual third and fourth typed reads:",p,rec,[8*sum(a) for a in rec])

if __name__=="__main__":
 conditional_xi_reads(nn,p)
