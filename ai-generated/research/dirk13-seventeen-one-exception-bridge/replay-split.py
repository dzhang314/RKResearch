from flint import nmod_poly
import sys,runpy,json
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
from functools import cache
from math import prod
from sympy import primerange
import numpy as np
from pathlib import Path
D=str(Path(__file__).resolve().parent);sys.path.insert(0,D);import physical10 as base
from pathlib import Path
HE=[301,-7266,54936,-184128,303534,-241164,73788]
p=None
for pp in primerange(101,60000):
 pp=int(pp)
 if not HE[-1]%pp:continue
 h=nmod_poly(HE,pp);X=nmod_poly([0,1],pp)
 if pow(X,pp,h)==X and not any(sum(a*pow(q,i,pp)for i,a in enumerate(HE))%pp==0 for q in (0,1,pow(2,-1,pp))):
  if len(h.roots())!=6:continue
  p=pp;R=[int(t) for t,u in h.roots()];break
assert p;print('split prime',p,R,flush=True)
def sc(q):
 q=Q(str(q));return q.numerator*pow(q.denominator,-1,p)%p
def pol(P,x):return sum(sc(P[i])*pow(x,i,p)for i in range(len(P)))%p
def rw(M):
 B=np.array(M,dtype=np.int64).copy()%p;ip=0;piv=[]
 for j in range(B.shape[1]):
  z=np.nonzero(B[ip:,j])[0]
  if not len(z):continue
  q=z[0]+ip;B[[q,ip]]=B[[ip,q]];B[ip]=B[ip]*pow(int(B[ip,j]),-1,p)%p
  v=B[:,j].copy();v[ip]=0;B=(B-v[:,None]*B[ip])%p;piv.append(j);ip+=1
  if ip==len(B):break
 return B[:ip],piv
def null(M):
 A,P=rw(M);n=M.shape[1];F=[j for j in range(n)if j not in P];B=np.zeros((len(F),n),dtype=np.int64)
 for k,j in enumerate(F):B[k,j]=1;B[k,P]=-A[:,j]%p
 return B
def solve(M,b):
 A,P=rw(np.column_stack([M,b]));n=M.shape[1]
 if n in P:return None
 a=np.zeros(n,dtype=np.int64);a[P]=A[:,-1];return a
e=sc(base.e);Y=np.array([*R,e,1],dtype=int);y=(1-Y)%p;v=np.array([*(pol(base.vp,q)for q in R),sc(base.ve),sc(base.vt)])
V=np.array([[pow(q,j,p)for q in R]for j in range(6)],dtype=np.int64); wr=solve(V,np.array([sc(base.mu[i]-(base.b0 if i==0 else 0))for i in range(6)]));w=np.array([*wr,sc(base.be),sc(base.bt)]);old=np.array([[sc(q)for q in r]for r in base.A]);Dec=np.array([[sc(q)for q in r]for r in base.DD]);bv=np.array([sc(base.b0)]+[0]*8+list(w))
E=np.array([[pow(int(q),j,p)for j in range(6)]for q in Y]);J=np.array([[(pow(int(q),j+1,p)*pow(j+1,-1,p)+t*int(j==5))%p for j in range(6)]for q,t in zip(Y,v)])
K=np.zeros((8,8),dtype=np.int64)
for j,q in enumerate(R):
 K[j,j]=pol(base.d,q); K[6,j]=w[j]*pow(int(w[6]),-1,p)*pol(base.t,q)%p
 K[7,j]=w[j]*pow(int(w[7]),-1,p)*pol(base.u,q)%p
K[6,6]=sc(base.de);K[7,6]=w[6]*pow(int(w[7]),-1,p)*sc(base.de)%p
def phys(K):
 A=np.zeros((17,17),dtype=np.int64);A[:9,:9]=old;A[9:,:9]=((J-K@E)%p)@Dec%p;A[9:,9:]=K;return A
A=phys(K);fields=[0]*8
dirs=[]; dKs=[]
for j in range(8):
 M=np.array([[w[q]*pow(int(y[q]),k,p)%p for q in range(j,8)]for k in range(3)],dtype=np.int64)
 for v in null(M):
  C=np.zeros((8,8),dtype=np.int64);C[j:,j]=v;dirs.append((phys((K+C)%p)-A)%p);dKs.append(C)
DP=np.array(dirs);O=np.zeros((8,8),dtype=np.int64);print('fixed G allowed genuine physical tap freedoms',len(DP))
@cache
def part(n,m=1):return [()] if n==0 else [(k,*u)for k in range(m,n+1)for u in part(n-k,k)]
def check(K,N,dmat):
 A=phys(K);T=[[]];taps=[];gs=[];dts=[];bad=[];Jj=[];rhs=[];n0=len(dmat);dmat=np.array(dmat)
 for k in range(1,N+1):
  T.append([]);bs=0
  for sz in part(k-1):
   pool=[combinations_with_replacement(T[i],sz.count(i))for i in sorted(set(sz))]
   for ms in product(*pool):
    t=tuple(j for ss in ms for j in ss);v=np.ones(17,dtype=np.int64);dv=np.zeros((n0,17),dtype=np.int64)
    for j in t:
     if n0:dv=(dv*taps[j]+dts[j]*v)%p
     v=v*taps[j]%p
    g=k*prod(gs[j]for j in t)%p;err=(int(bv@v)*g-1)%p
    bs+=int(err!=0);ts=len(gs);T[k].append(ts);gs.append(g);taps.append(A@v%p)
    if n0:
     dts.append(((dmat@v)+dv@A.T)%p)
     if k==N:Jj.append(((dv@bv)*g)%p);rhs.append(-err%p)
  bad.append(bs)
 return bad,np.array(Jj),np.array(rhs)
bad,M,B=check(K,11,DP);r,a=len(rw(M)[1]),len(rw(np.column_stack([M,B]))[1]);print('true baseline fails',bad,'rank/aug',r,a,flush=True)
aa=solve(M,B)
if aa is not None:
 d=sum((x*mat for x,mat in zip(aa,dKs)),O)%p;C=(K+d)%p
 print('updated',check(C,13,[])[0],flush=True)
