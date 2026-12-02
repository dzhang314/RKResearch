"""Boundary determinants, normalized Poisson product and inverse Fourier interpolation."""
from aggregate import samples,sample
from flint import nmod_poly as P,nmod_mat as M
from itertools import product,combinations
from functools import lru_cache
from math import prod
import sys,time,json
def dat(p,q,u):
 X=P([0,1],p);C=lambda a:a if isinstance(a,P) else P([a],p);iv=lambda a:P([pow(int(a[0]),-1,p)],p)if a.degree()==0 else (_ for _ in()).throw(ValueError('nonconst'))
 a,b=sample(C(q),C(u),X,C,iv,divmod);r=samples(C(q),C(u),X,C,iv)
 return (a,b+[r])
@lru_cache(None)
def mon(n,d):
 return [(a,)+b for a in range(d+1)for b in mon(n-1,d-a)]if n>1 else [(d,)]
@lru_cache(None)
def template(tag):
 # coordinates in the order Lambda,E,T; remove a coordinate to specialize to the chosen hyperplane
 allowed=[list(range(4)),list(range(3)),list(range(2))]
 if tag in('T0','T1'):allowed[-1]=[int(tag=='T0')]
 elif tag=='E0':allowed[1]=[1,2]
 elif tag=='L2':allowed[0]=[0,1,3]
 dims=[len(a)-1 for a in allowed]
 m=[sum(dims[:i])for i in range(3)]
 src=list(product(*(mon(k+1,d)for k,d in zip(dims,m))));dst=list(product(*(mon(k+1,d+1)for k,d in zip(dims,m))));inds={a:i for i,a in enumerate(dst)};n=len(src)*6;assert n==len(dst)
 dest=[]
 for i,js,es,ts in product(range(6),*(range(len(a))for a in allowed)):
  j,e,t=[allowed[k][x]for k,x in enumerate((js,es,ts))]
  locs=[];sel=(js,es,ts)
  for b,s in enumerate(src):
   inc=tuple(tuple(x+int(a==sel[k])for a,x in enumerate(v))for k,v in enumerate(s));locs.append(inds[inc]*n+i*len(src)+b)
  dest.append((i,j,e,t,locs))
 return n,dest,dst
def matrix(p,F,tag):
 n,dest,_=template(tag);a=[0]*(n*n)
 for i,j,e,t,locs in dest:
  v=F[i][j][e][t]
  for ind in locs:a[ind]=v
 return M(n,n,a,p)
def fft(f,w,p):
 n=len(f);R=f[:];j=0
 for i in range(1,n):
  k=n>>1
  while j&k:j^=k;k>>=1
  j^=k
  if i<j:R[i],R[j]=R[j],R[i]
 n0=2
 while n0<=n:
  ww=pow(w,n//n0,p);k=n0//2
  for s in range(0,n,n0):
   v=1
   for j in range(s,s+k):
    a=R[j];b=R[j+k]*v%p;R[j]=(a+b)%p;R[j+k]=(a-b)%p;v=v*ww%p
  n0*=2
 return R
def minors(qq,D,p):
 O=P([],p);one=P([1],p);N=len(qq[0]);par={(0,0):one}
 def get(B,js):
  if not B:return one
  key=(B,js)
  if key not in par:
   i=(B&-B).bit_length()-1;g=O;k=0
   for j in range(N):
    if js&(1<<j):
     v=qq[i][j]*get(B^(1<<i),js^(1<<j));g=g-v if k%2 else g+v;k+=1
   par[key]=g%D
  return par[key]
 return [get(sum(1<<i for i in ix),31)for ix in combinations(range(len(qq)),5)]
@lru_cache(None)
def pivots():
 _,_,dst=template('T0')
 # In the tau-leading matrix the singleton T factor carries no independent label.
 jj=lambda j,e:next(i for i,r in enumerate(dst)if r[:2]==(tuple(int(k==j)for k in range(4)),e))
 return [jj(2,(4,0,0)),jj(2,(3,1,0)),jj(2,(3,0,1)),jj(3,(4,0,0))]
def project(p,F,Q):
 # build T=inf and T=0 pencils and the two other unit denominator resultants
 N=matrix(p,F,'T0');dN=int(N.det())
 if not dN:return 'Tinf'
 C=-(matrix(p,F,'T1')*N.inv());D=C.charpoly()
 if D.degree()!=60 or not D.gcd(D.derivative()).is_one():return 'mult'
 s=M(1,60,[(-3)**(j%8)+j*j for j in range(60)],p);ut=s;ii=pivots();dat=[[int(ut[0,i])]for i in ii]
 for k in range(1,60):
  ut=ut*C+int(D[60-k])*s
  for v,i in zip(dat,ii):v.append(int(ut[0,i]))
 Y,A,B,L=[P(row[::-1],p) for row in dat];ny=int(D.resultant(Y))
 if not ny:return 'pivot'
 de=int(matrix(p,F,'E0').det());dl=int(matrix(p,F,'L2').det());assert de*dl
 co=(pow(dN,5,p)*pow(de,5,p)*pow(dl,2,p)*pow(ny,-7,p))%p
 T=P([0,1],p);f=(Y,A,B);Tf=[(T*a)%D for a in f];qq=[]
 for row in Q:
  v=[sum((a*d[0]+b*d[1]for a,b,d in zip(f,Tf,c)),P([],p))for c in row]
  qq.append(v[:3]+[(Y*v[3]+L*v[4])%D,(Y*v[5]+L*v[6])%D])
 pols=minors(qq,D,p);return [int(D.resultant(g))*co%p for g in pols]
