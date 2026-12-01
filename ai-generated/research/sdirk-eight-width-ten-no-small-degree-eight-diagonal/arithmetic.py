from ioexact import *
from flint import nmod_poly as F
import ctypes as ct,numpy as np,subprocess,tempfile,sys,os
def base(p):
 # Check primality in integer arithmetic; the root has exact power-of-two order.
 from math import isqrt
 assert all(p%i for i in range(2,isqrt(p)+1));t=next(i for i in range(2,p)if pow(i,(p-1)//2,p)==p-1);w=pow(t,(p-1)//N,p);assert pow(w,N//2,p)==p-1 and pow(w,N,p)==1;return t,w
def build(path):
 dest=Path(path)/'ratio-sections.so';subprocess.run([os.environ.get('CC','cc'),'-O3','-std=c11','-fPIC','-shared',str(D/'engine.c'),'-o',str(dest)],check=True);return ct.CDLL(str(dest))
def ptr(a):return a.ctypes.data_as(ct.POINTER(ct.c_uint32))
def coeff(p,W):
 out=[]
 for v in W:
  d=v.degrees();a=np.zeros((d[2]+1,d[1]+1,d[0]+1),dtype=np.uint32)
  for (i,j,k),c in v.to_dict().items():a[int(k),int(j),int(i)]=int(c)%p
  out.append(a)
 return out
def grid(lib,v,n,om,scale):
 k,s,g=v.shape;o=np.empty((n,k,s),dtype=np.uint32);lib.table(n,om,scale,k*s,g-1,ptr(v),ptr(o));return o
def top(a,n,p):return F([int(a[n-j,j])if n-j<a.shape[0]and j<a.shape[1]else 0 for j in range(n+1)],p)
def polyvec(d,p):return [F(list(map(int,a)),p)for a in d]
def ev(a,y,m):
 r=F([],m.modulus())
 for k in reversed(a):r=(r*y+k)%m
 return r
def certified(p,lib,ss,gg,h,j,om):
 out=np.zeros((3,512),dtype=np.uint32);res=lib.section(ptr(ss),ptr(gg),om,ptr(out))
 if res:return None,'PRS'+str(res)
 f,a,b=polyvec(out,p)
 if f.degree()!=270 or not f.gcd(f.derivative()).is_one():return None,'nonseparating'
 w,iv,_=b.xgcd(f)
 if not w.is_one():return None,'RUR leading'
 f*=pow(int(f.leading_coefficient()),-1,p);y=(-a*iv)%f
 T=top(ss,18,p);U=top(gg,15,p)
 if T.degree()<18 and U.degree()<15:return None,'infinity'
 if T.is_zero()or U.is_zero():return None,'infinite ratio pair'
 n,m=T.degree(),U.degree();r=int(T.resultant(U))*(pow(int(T.leading_coefficient()),15-m,p)if n==18 else(-1)**(15*(18-n))*pow(int(U.leading_coefficient()),18-n,p))%p
 if not r:return None,'infinite ratio pair'
 assert ev(polyvec(ss,p),y,f).is_zero()and ev(polyvec(gg,p),y,f).is_zero()
 # 270 distinct affine common points and no infinity use the entire plane degree 18*15.
 return [int(f.resultant(ev(polyvec(a,p),y,f)))*pow(r,e,p)%p for a,e in((h,43),(j,44))],None
def multiply(ws,p):
 while len(ws)>1:ws=[ws[i]*ws[i+1]if i+1<len(ws)else ws[i]for i in range(0,len(ws),2)]
 return ws[0]if ws else F([1],p)
def recover(p,lib,values,om):
 empty=[i for i,v in enumerate(values)if v is None];e=multiply([F([-pow(om,i,p),1],p)for i in empty],p)
 assert e.degree()==len(empty)and e.degree()+max(CAP)<N
 cf=np.array(list(map(int,e)),np.uint32);es=np.empty(N,np.uint32);lib.table(N,om,1,1,e.degree(),ptr(cf),ptr(es))
 assert all((not es[i])==(t is None)for i,t in enumerate(values));z=[]
 for k in range(2):
  a=np.array([0 if t is None else int(es[i])*t[k]%p for i,t in enumerate(values)],np.uint32);lib.reverse_fft(N,om,ptr(a));h,r=divmod(F(list(map(int,a)),p),e);assert r.is_zero()and h.degree()<=CAP[k]and not h.is_zero();z.append(h)
 z.append(z[0].gcd(z[1]));assert [list(map(int,f))for f in z]==projected(p);return z
def run(W,p,lib,all_sections=True):
 assert lib.init(p)==0;v=coeff(p,W);gen,om=base(p);v0,bad=tape(p);rt=pow(gen,(p-1)//512,p)
 if all_sections:
  for j in range(128):
   samp=[grid(lib,t,512,pow(om,128,p),pow(om,j,p))for t in v]
   for k in range(512):
    # The 55k-degree integer inputs are not supplied by the recorded modular values.
    a,c=certified(p,lib,*(s[k] for s in samp),rt);assert a==v0[j+128*k]
 z=recover(p,lib,v0,om)
 print('certified ordinary triple-resultant reductions',p,'accepted',N-sum(bad.values()),'erasures',sorted(bad.items()),'orders/degrees',[(next(i for i,x in enumerate(v)if x),v.degree())for v in z],flush=True)
 return z
