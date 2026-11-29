import sys
from pathlib import Path; sys.path.insert(0,str(Path(__file__).resolve().parent))
import branch as f
import numpy as np
from sympy import primerange
from itertools import permutations
from math import prod
from collections import Counter
from flint import nmod_poly
for pp in primerange(1009,3000):
 def red(v):return int(v.p)*pow(int(v.q),-1,pp)%pp
 h=nmod_poly([red(q) for q in f.mod.coeffs()],pp);rt=h.roots()
 if rt and pow(int(h.leading_coefficient()),-1,pp):p=int(pp);z=int(rt[0][0]);break
def at(a):return sum(red(q)*pow(z,j,p) for j,q in enumerate(a.coeffs()))%p
x0=list(map(at,f.x));w0=list(map(at,f.w));s0=list(map(at,f.S));b0=list(map(at,f.B));ff0=list(map(at,f.FF))
assert len(set(x0))==9 and all(w0+b0[:8]+s0[:8])
def rr(A):
 A=np.array(A,dtype=np.int64).copy()%p;row=0
 for j in range(A.shape[1]):
  ids=np.nonzero(A[row:,j])[0]
  if not len(ids):continue
  k=row+ids[0];A[[k,row]]=A[[row,k]];A[row]=A[row]*pow(int(A[row,j]),-1,p)%p
  v=A[:,j].copy();v[row]=0;A=(A-v[:,None]*A[row])%p;row+=1
  if row==len(A):break
 return row
def case(P):
 ii=list(P)+[8];x,w,S,B,F=([vec[i]for i in ii]for vec in (x0,w0,s0,b0,ff0));y=[(1-v)%p for v in x]
 beta=[pow(B[i]*prod(x[i]-x[j]for j in range(8)if i!=j)%p,-1,p)for i in range(8)]
 g0=w[7]*pow(y[7],3,p)*pow(6,-1,p)%p;la=g0*pow(beta[-1],-1,p)%p;G=[la*v%p for v in beta]+[0];g=[v*pow(b,-1,p)%p for v,b in zip(G,w)]
 jjj=(0,1,3,4);PF=[[B[i]*pow(x[i],d,p)%p for i in range(9)]for d in jjj];U=np.asarray(PF,dtype=np.int64)
 n0=np.zeros((9,9),dtype=np.int64)
 for j in range(7):
  t=(g[j]-pow(y[j],3,p)*pow(6,-1,p))*pow(y[7]*(y[7]-y[j])%p,-1,p)%p;d=(y[j]*pow(2,-1,p)-y[7]*t*pow(y[j],-1,p))%p
  n0[j,j]=d;n0[7,j]=w[j]*pow(w[7],-1,p)*t%p;n0[8,j]=w[j]*pow(w[8],-1,p)*(y[j]-t-d)%p
 n0[7,7]=y[7]*pow(2,-1,p)%p;n0[8,7]=w[7]*pow(w[8],-1,p)*n0[7,7]%p
 n0[:,0]=(n0[:,0]+((np.array(F)-n0@np.array(S))*pow(S[0],-1,p)))%p
 W=np.array([[w[i]*pow(y[i],d,p)%p for i in range(9)]for d in range(6)]);G=np.array(G)
 v3=(n0.T@W[3]-W[4]*pow(4,-1,p))%p;vh=n0.T@G%p;v4=(n0.T@W[4]-W[5]*pow(5,-1,p))%p;vg=n0.T@(np.array(y)*G%p)%p
 res=np.array([*(U@v3%p),*(U@vh%p),*(U[:3]@v4%p),*(U[:3]@vg%p)],dtype=np.int64)
 C=[]
 for j in range(1,6):
  val=(U[:,j]-S[j]*pow(S[0],-1,p)*U[:,0])%p
  for l in range(j+3,9):
   I=[j,j+1,j+2,l];coeff=[pow(prod(y[h]-y[v]for v in I if h!=v)%p,-1,p) for h in I]
   h=sum(q*g[i]for i,q in zip(I,coeff))%p;d=sum(y[v]for v in I)%p;a=sum(q*y[i]*g[i]for i,q in zip(I,coeff))%p
   C.append([*val,*(h*val%p),*(d*val[:3]%p),*(a*val[:3]%p)])
 M=np.asarray(C).T
 return rr(M),rr(np.column_stack([M,res]))
print('prime',p,'theta residue',z,flush=True);import random
L=list(permutations(range(8)));random.Random(591).shuffle(L);stats=Counter()
for i,o in enumerate(L):
 r,a=case(o);stats[(r,a)]+=1
 assert (r,a)==(13,14), (o,r,a)
 if i==190:print('first',i,stats,flush=True)
assert (p,z)==(1019,929) and i+1==40320
print('checked',i+1,stats,flush=True)
