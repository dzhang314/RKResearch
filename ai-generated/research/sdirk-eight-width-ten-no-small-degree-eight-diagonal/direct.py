"""Alternate literal source, ordinary bivariate/resultant RUR, independent NTT verification and reverse-place lifts."""
from inputs import make
from ioexact import *
from arithmetic import base,polyvec,ev
from flint import nmod_mpoly_ctx as MM,nmod_poly as F
import numpy as np
from bounded import run as bounded
def fft(x,w,p):
 n=len(x);j=0
 for i in range(1,n):
  z=n//2
  while j&z:j^=z;z//=2
  j^=z
  if i<j:x[i],x[j]=x[j],x[i]
 m=1
 while m<n:
  om=pow(w,n//(2*m),p);roots=[1]
  for i in range(1,m):roots.append(roots[-1]*om%p)
  for i in range(0,n,2*m):
   for i0,w0 in enumerate(roots):
    j=i+i0;s=x[j];t=x[j+m]*w0%p;x[j]=(s+t)%p;x[j+m]=(s-t)%p
  m*=2
 return x
def sample(W,p,g):
 data=[]
 for x in W:
  n,s,b=x.degrees();a=np.zeros((b+1,s+1),dtype=np.int64);pw=[pow(g,i,p)for i in range(n+1)]
  for (i,j,k),v in x.to_dict().items():a[int(k),int(j)]=(int(a[int(k),int(j)])+int(v)*pw[int(i)])%p
  data.append(a)
 A=MM.get(('s','t'),p);source=[A.from_dict({(int(j),int(k)):int(d[k,j])for k,j in np.argwhere(d!=0)})for d in data[:2]];z=source[0].resultant(source[1],1).to_dict()
 if not z or max(i for i,j in z)!=270:return None
 f=F([int(z.get((i,0),0))for i in range(271)],p);assert all(not j for i,j in z)
 if not f.gcd(f.derivative()).is_one():return None
 f*=pow(int(f.leading_coefficient()),-1,p);a,b=[polyvec(d,p)for d in data[:2]]
 while a and b:
  c=b[-1];q,iv,_=c.xgcd(f)
  if not q.is_one():return None
  b=[(m*iv)%f for m in b];v=a[:]
  while len(v)>=len(b):
   j=len(v)-len(b);r=v[-1]
   for i in range(len(b)-1):v[j+i]=(v[j+i]-r*b[i])%f
   v.pop()
  while v and v[-1].is_zero():v.pop()
  a,b=b,v
 if len(a)!=2:return None
 y=-a[0];assert all(ev(polyvec(d,p),y,f).is_zero()for d in data[:2]);tops=[]
 for d,n in zip(data,(18,15)):
  tops.append(F([int(d[n-i,i])if n-i<d.shape[0]and i<d.shape[1]else 0 for i in range(n+1)],p))
 t,u=tops
 if not(t.degree()==18 or u.degree()==15)or t.is_zero()or u.is_zero():return None
 r=int(t.resultant(u))*(pow(int(t.leading_coefficient()),15-u.degree(),p)if t.degree()==18 else(-1)**(15*(18-t.degree()))*pow(int(u.leading_coefficient()),18-t.degree(),p))%p
 if not r:return None
 return [int(f.resultant(ev(polyvec(d,p),y,f)))*pow(r,n,p)%p for d,n in zip(data[2:],(43,44))]
def main():
 W=make(True)
 for p in PRIMES:
  _,om=base(p);vals,bad=tape(p);z=[F(a,p)for a in projected(p)];assert z[0].gcd(z[1])==z[2]
  for j,h in enumerate(z[:2]):
   assert h.degree()<=CAP[j];evs=fft(list(map(int,h))+[0]*(N-1-h.degree()),om,p)
   assert sum(t is not None for t in vals)>CAP[j];assert all(t is None or t[j]==a for t,a in zip(vals,evs))
  off=[]
  for g in range(2,200):
   if pow(g,N,p)==1:continue
   a=sample(W,p,g)
   if a is None:continue
   assert a==[int(y(g))for y in z[:2]];off.append((g,a))
   if len(off)==3:break
  assert len(off)==3;print('direct complete forward FFT and independent off-grid 270-point projective norms',p,off,flush=True)
 bounded(1)
if __name__=='__main__':main()
