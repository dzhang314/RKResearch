"""Two-residual constructive lifting of literal Boole reverse equations."""
from math import prod
from itertools import combinations
from pathlib import Path
from sys import argv
import json

p=int(argv[1]); src=Path(argv[2]); N=int(argv[3]) if len(argv)>3 else 1
J=json.loads(src.read_text()); x0=J['x']; assert len(x0)==11

def dot(a,b,m):return sum(x*y for x,y in zip(a,b,strict=True))%m

def affine(M,b,n,m,r):
 # The chosen pivots are already units in the residue field.
 R=[[x%m for x in row]+[t%m] for row,t in zip(M,b,strict=True)]; piv=[]; i=0
 for k in range(n):
  j=next((j for j in range(i,len(R))if R[j][k]%p),None)
  if j is None:continue
  R[i],R[j]=R[j],R[i];u=pow(R[i][k],-1,m);R[i]=[u*x%m for x in R[i]]
  for j in range(len(R)):
   if j!=i and R[j][k]:
    u=R[j][k];R[j]=[(a-u*b)%m for a,b in zip(R[j],R[i],strict=True)]
  piv.append(k);i+=1
 assert i==r and all(not q[-1]for q in R[i:])
 a=[0]*n;K=[]
 for j,k in enumerate(piv):a[k]=R[j][-1]
 for k in range(n):
  if k not in piv:
   v=[0]*n;v[k]=1
   for j,l in enumerate(piv):v[l]=-R[j][k]%m
   K.append(v)
 return a,K

def inputs(x,m):
 X=[0,*x]; assert len(set(z%p for z in X))==12
 inv=[pow(k+1,-1,m)for k in range(12)]
 W={}
 for z in X:
  u=[1]
  for v in X:
   if v!=z:u=[(a-v*b)%m for a,b in zip([0]+u,u+[0],strict=True)]
  W[z]=dot(inv,u,m)*pow(prod(z-v for v in X if z!=v)%m,-1,m)%m
 # The pointed degree-11 quadrature holds before any of the residual equations.
 assert all(sum(W[z]*pow(z,k,m)for z in X)%m==a for k,a in enumerate(inv))
 y=[(1-z)%m for z in x];w=[W[z]for z in x]
 gc=[pow(z*prod(z-v for v in x[1:] if v!=z)%m,-1,m)for z in x[1:]]
 a=w[1]*pow(y[1],3,m)*inv[5]*pow(gc[0],-1,m)%m
 b=w[2]*pow(y[2],3,m)*inv[5]*pow(gc[1],-1,m)%m
 H=(b-a)*pow((x[2]-x[1])%m,-1,m)%m; S=(a-H*x[1])%m
 G=[0]+[((S+H*v)*e)%m for v,e in zip(x[1:],gc,strict=True)]
 WW=[[w[i]*pow(y[i],j,m)%m for i in range(11)]for j in range(6)]
 xg=[a*b%m for a,b in zip(x,G,strict=True)]
 return W[0],w,y,G,WW,xg

def program(x,m,make=False):
 x=[*x[:8],2*pow(3,-1,m)%m,pow(2,-1,m),pow(3,-1,m)]
 w0,w,y,G,W,XG=inputs(x,m)
 mod=lambda a:a%m;I=pow(2,-1,m);T=pow(3,-1,m);Q=pow(4,-1,m);H=pow(5,-1,m)
 # Terminal and first two ordinary rows use genuine trapezoidal reads.
 assert w[0]%p
 r=[[0]]
 for i in (1,2):
  v=[0]*(i+1);v[i]=y[i]*I%m;v[0]=w[i]*v[i]*pow(w[0],-1,m)%m;r.append(v)
 b=[(v,[])for v in r]
 # Matrix A_i represents five required literal reads through actual prefix i.
 for i in range(3,11 if make else 8):
  Z=[W[1][i],W[2][i]*I,(W[3][i]*T+G[i]),(W[4][i]*Q+3*y[i]*G[i]*I),y[i]*G[i]*I]
  M=[v[:i+1] for v in (*W[:4],G)]
  if i==3:
   q=affine(M[:4],Z[:4],i+1,m,4)
   r1=(dot(q[0],G[:i+1],m)-Z[4])%m
  else:q=affine(M,Z,i+1,m,5)
  b.append(q)
  if make:
   for k,v in enumerate(M):
    assert dot(q[0],v,m)==Z[k]%m
    assert all(not dot(d,v,m)for d in q[1])
 # Test polynomials isolate each future row separately among rows 5,6,7.
 # All vanish at copies, and the terminal contribution is zero.
 def scalar_poly(z,k):
  return z*prod(z-v for v in x[8:])*prod(z-x[j] for j in (5,6,7)if j!=k)%m
 def pair(row,i,subtract):
  return ((dot(row,W[4][:i+1],m)-(W[5][i]*H if subtract else 0))%m,dot(row,XG[:i+1],m))
 def response(k):
  rr=[0,0]
  for i,(r,L) in enumerate(b):
   f=scalar_poly(x[i],k);a,c=pair(r,i,True)
   rr[0]=(rr[0]+f*a)%m;rr[1]=(rr[1]+f*c)%m
  S=[tuple(f*t%m for t in pair(d,k,False)) for f in (scalar_poly(x[k],k),) for d in b[k][1]]
  return rr,S
 r5,s5=response(5);assert len(s5)==1
 sf=s5[0];assert any(t%p for t in sf)
 r2=(r5[0]*sf[1]-r5[1]*sf[0])%m
 if not make:return r1,r2
 assert r1==r2==0
 K=[r[:]for r,L in b]
 for k in (5,6,7):
  R,S=response(k)
  aa,_=affine([list(t) for t in zip(*S)],[-x for x in R],len(S),m,1 if k==5 else 2)
  for v,d in zip(aa,b[k][1],strict=True):
   K[k]=[(a+v*b)%m for a,b in zip(K[k],d,strict=True)]
 return dict(x=x,w=w,w0=w0,K=[a+[0]*(10-i)for i,a in enumerate(K)],G=G)

if not program(x0,p)==(0,0):raise ArithmeticError('not a root at origin')
program(x0,p,True)  # All remaining slope ranks and literal reads already hold in the residue field.
F=program(x0,p*p); assert all(f%p==0 for f in F)
C={}
for i in range(1,8):
 xx=x0[:];xx[i]+=p
 U=program(xx,p*p)
 assert all((a-b)%p==0 for a,b in zip(U,F,strict=True))
 C[i]=tuple((a-b)//p%p for a,b in zip(U,F,strict=True))
hits=[]
for i,j in combinations(C,2):
 c,d=C[i];e,f=C[j];rank=(c*f-d*e)%p
 if rank:hits.append((i,j,c,d,e,f,rank))
print('p',p,'Jacobian column pairs',C,'nonzero two-variable minors',len(hits))
if not hits:raise ArithmeticError('no transverse pair')
i,j,c,d,e,f,rank=hits[0];print('selected positions and Jacobian (columns)',hits[0])
s=x0[:];m=p;inv=pow(rank,-1,p)
for k in range(1,N):
 assert all(z==0 for z in program(s,m))
 Qm=m*p;u,v=program(s,Qm);assert u%m==v%m==0
 z=(v//m*e-u//m*f)*inv%p; t=(u//m*d-v//m*c)*inv%p
 s[i]+=m*z;s[j]+=m*t;m=Qm
 assert program(s,m)==(0,0)
 witness=program(s,m,True)
 Path(f'boole17-lift-f{p}^{k+1}.json').write_text(json.dumps(witness,separators=(',',':'))+'\n')
 print('lift degree',k+1,'adjustments',z,t,'literal low/top solved',flush=True)
