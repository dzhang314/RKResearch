"""Deterministic elementary modular-rank certificates for every terminal projective tangent."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parent.parent/'sdirk-eight-width-ten-no-positive-diagonal-valuation-at-786433'
sys.path.insert(0,str(base))
import driver as src
import cones as c
from functools import lru_cache
from hashlib import sha256
import json
p=786433
@lru_cache(None)
def mons(d):return [(i,j,d-i-j)for i in range(d+1)for j in range(d-i+1)]
def reduced(v,f):
 # No finite-field library arithmetic: coefficients ascending, divisor monic.
 a=list(v);d=len(f)-1
 while len(a)>d:
  b=a.pop()%p;start=len(a)-d
  if b:
   for k in range(d):a[start+k]=(a[start+k]-b*f[k])%p
 return [k%p for k in a]+[0]*(d-len(a))
def block(q,f):
 a=[(int(z.p)*pow(int(z.q),-1,p))%p for z in q];d=len(f)-1
 return [reduced([0]*i+a,f)for i in range(d)]
def pivots(M,n):
 B={};chosen=[]
 for i,row in enumerate(M):
  a=row[:]
  for j in range(n):
   w=a[j]
   if not w:continue
   if j not in B:
    v=pow(w,-1,p);B[j]=[x*v%p for x in a];chosen.append(i);break
   b=B[j];a[j:]=[(v-w*z)%p for v,z in zip(a[j:],b[j:])]
  if len(B)==n:return chosen
 return None
def det(M):
 a=[r[:]for r in M];n=len(a);d=1
 for k in range(n):
  i=next((i for i in range(k,n)if a[i][k]),n)
  if i==n:return 0
  if i!=k:a[i],a[k]=a[k],a[i];d=-d
  h=a[k][k];d=d*h%p;ih=pow(h,-1,p)
  for j in range(k+1,n):
   if a[j][k]:
    w=a[j][k]*ih%p;a[j][k:]=[(v-w*z)%p for v,z in zip(a[j][k:],a[k][k:])]
 return d
certs=[]
def one(K,gr,h,tag):
 f=[int(z)for z in h];d=len(f)-1;iv=pow(f[-1],-1,p);f=[z*iv%p for z in f];ps=[]
 for n,(e,w)in gr.items():
  t={k:block(a,f)for k,a in w.items()};t={k:v for k,v in t.items()if any(any(r)for r in v)}
  if t:ps.append((e,t))
 for D in range(1,33):
  m=mons(D);idx={a:i for i,a in enumerate(m)};N=d*len(m);rows=[]
  if sum(d*len(mons(D-e))for e,w in ps if e<=D)<N:continue
  for e,w in ps:
   if D<e:continue
   for i,j,k in mons(D-e):
    rs=[[0]*N for z in range(d)]
    for (u,v,x),b in w.items():
     col=d*idx[i+u,j+v,k+x]
     for r,bs in zip(rs,b):r[col:col+d]=bs
    rows.extend(rs)
  inds=pivots(rows,N)
  if inds is not None:
   # Re-read the selected rows from the original coefficient matrix and use an independent column-pivoted determinant.
   mat=[rows[i]for i in inds];dd=det([list(x)for x in zip(*mat)]);assert dd
   certs.append((tag,f,D,N,inds,dd));return
 raise AssertionError(('full homogeneous span not found',tag,f))
def check(K,dt,tag):
 g=c.groups(dt);mf=c.normw(K.f,K)
 for h,e in mf.factor()[1]:assert e==1;one(K,g,h,tag)
def walk(K,dt,tag,level=0,maxlevel=6):
 try:fs,ls=c.flex(K,dt)
 except (StopIteration,AssertionError,ValueError,RuntimeError):ls=None
 if ls is not None:
  if not ls:check(K,dt,tag);return True
  a,b=ls[0];assert int(a.denom())%p and int(b.denom())%p and level<maxlevel
  return walk(K,c.apply(K,fs,a,b),tag+'/f',level+1,maxlevel)
 ct=c.count(K,dt)
 if not ct:check(K,dt,tag);return True
 dirs=c.getdirs(K,dt);c.checkdirections(K,dt,dirs);assert sum(I.n for I,*_ in dirs)==ct;c.distinct(dirs);assert level<maxlevel
 for j,(I,r,pp,a,b)in enumerate(dirs):walk(I,c.apply(I,c.perm(c.tofield(dt,r,I),pp),a,b),tag+'/'+str(j),level+1,maxlevel)
 return True
def run(ds):
 src.solve=walk;src.finite(ds);src.infinity(ds)
 for tag,f,D,n,rows,d in certs:print('span witness',tag,'modulus',f,'degree',D,'size',n,'minor rows',rows,'det',d)
 print('distinct terminal charts',len({x[0]for x in certs}),'residue embeddings',len(certs),'max homogeneous degree',max(x[2]for x in certs),'max base-field minor size',max(x[3]for x in certs),'total certified ranks',sum(x[3]for x in certs))
if __name__=='__main__':run(src.prepare('--literal' in sys.argv))
