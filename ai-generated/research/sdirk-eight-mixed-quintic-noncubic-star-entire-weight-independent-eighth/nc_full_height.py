from nc_full_cardinals import *
from heights2 import components
from ctypes import *
from time import monotonic
from os import environ
from math import gcd
from flint import fmpz
from tempfile import TemporaryDirectory
import subprocess
here=Path(__file__).resolve().parent
td=TemporaryDirectory(prefix='rk8-source-sylvester-')
libp=Path(td.name)/'sylvester.so'
subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(here/'indexed_sylvester.cc'),'-o',str(libp)],check=True)
lib=CDLL(str(libp));fnt=lib.rk_res_ntt;ptr=POINTER(c_uint32);fnt.argtypes=[c_uint32,c_int,c_int,c_int,ptr,c_int,c_int,ptr,ptr];fnt.restype=c_int
def arr(z):
 ds=z.to_dict();nt,_,ns=z.degrees();return ns,nt,(c_uint32*((nt+1)*(ns+1)))(*[int(ds.get((i,0,j),0)) for j in range(ns+1) for i in range(nt+1)])
def go(p0,q1,q2):
 n,nt,a=arr(q1);m,mt,b=arr(q2);N=max(2,1<<(n*mt+m*nt).bit_length());out=(c_uint32*N)();rc=fnt(p0,N,n,nt,a,m,mt,b,out);assert rc==0,(p0,N,rc);return nmod_poly(list(out),p0)
def test0():
 P=nmod_mpoly_ctx.get(('t','r','p'),65537);t,r,s=P.gens();A=(t**4+1)*s**3+(t+3)*s**2+1;B=(t**2+1)*s**2+t*s+2
 for a,b in ((A,B),(B,A),(t*s**3+s+1,t*s*s+3),(t*s**3+s+1,s*s+3),(s**3+1,t*s*s+3),(s**2,s+1),(3*s*s+1,7*s+1)):
  assert go(65537,a,b)==uni(a.resultant(b,2),65537)
 print('fixed-leading and simultaneous drop fixtures passed',flush=True)
def primes(start,depth=8192):
 for k in range(start//depth,2**31//depth):
  p=k*depth+1
  if not fmpz(p).is_prime():continue
  f=nmod_poly([2,-1,-4,1],p);ls=f.factor()[1]
  if len(ls)==3:yield p,sorted((-int(q[0]))%p for q,e in ls)

from flint import fmpz_poly
def dense(z):
 cs=components(z);ct=0
 for a in cs:
  for x in a.to_dict().values():ct=gcd(ct,int(x))
 ds=[x.to_dict() for x in cs];n=z.degrees()[3];nt=z.degrees()[1];data=[[int(x.get((i,j),0))//ct for x in ds] for j in range(n+1) for i in range(nt+1)]
 M=sum(sum(abs(a)*5**j for j,a in enumerate(row)) for row in data);return data,n,nt,M
def pad(d,p,u):
 vals,n,nt,_=d;u2=u*u%p;return (c_uint32*len(vals))(*[(a+b*u+c*u2)%p for a,b,c in vals])
def one(d,e,p,u,N):
 aa=pad(d,p,u);bb=pad(e,p,u);v=(c_uint32*N)();assert fnt(p,N,d[1],d[2],aa,e[1],e[2],bb,v)==0;return list(v)
def weights(us,p):
 ls=[]
 for i,u in enumerate(us):
  v,w=[a for j,a in enumerate(us) if i!=j];s=pow((u-v)*(u-w)%p,-1,p);ls.append((v*w*s%p,-(v+w)*s%p,s))
 return ls
def crtu(A,B,tag):
 d,e=dense(A),dense(B);n,nt=d[1:3];m,mt=e[1:3];cap=n*mt+m*nt;N=1<<cap.bit_length();bound=pow(d[3],m)*pow(e[3],n);print('determinant exact ℓ1 cubic-ring bound bits; t cap; transform length',tag,bound.bit_length(),cap,N,flush=True);C=[[0]*(cap+1) for j in range(3)];mod=1;ctr=0;start=monotonic();
 for p0,us in primes(2**29,N):
  xs=[one(d,e,p0,u,N) for u in us];assert all(not any(q[cap+1:]) for q in xs);wf=weights(us,p0);iv=pow(mod%p0,-1,p0)
  for j in range(3):
   a,b,c=[w[j] for w in wf];cs=C[j]
   for k in range(cap+1):
    v=(a*xs[0][k]+b*xs[1][k]+c*xs[2][k]-cs[k])*iv%p0;cs[k]+=v*mod
  mod*=p0;ctr+=1
  if mod>2*bound:break
 assert mod>2*bound
 C=[[x if x<=mod//2 else x-mod for x in z] for z in C];assert max(abs(x) for z in C for x in z)<=bound;ct0=0
 for z in C:
  for x in z:ct0=gcd(ct0,x)
 C=[[x//ct0 for x in z] for z in C];ans=[fmpz_poly(z) for z in C]
 print('certified CRT coverage',tag,ctr,mod.bit_length(),'bound',bound.bit_length(),flush=True)
 print('complete uniquely determined exact original t degree, primitive coefficient bits',tag,[z.degree() for z in ans],max(abs(x).bit_length() for z in C for x in z),flush=True)
 # Independent FLINT image with a fresh unrelated prime, including all cubic coefficient specialization.
 for p0,u0 in ((977,754),(5023,3020),(16033,2796)):
  x=uni(mr(A,p0,u0).resultant(mr(B,p0,u0),2),p0);v=sum((nmod_poly([a%p0 for a in z],p0)*pow(u0,j,p0) for j,z in enumerate(C)),nmod_poly([],p0));assert v/v.leading_coefficient()==x/x.leading_coefficient()
 return ans
