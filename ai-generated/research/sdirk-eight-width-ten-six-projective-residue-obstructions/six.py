from necessary import *
from arithmetic import base,build,coeff,grid,ptr,polyvec,top,ev,multiply
from ioexact import N,projected
from flint import nmod_poly as F
from collections import Counter
import gzip,json,tempfile,sys,numpy as np
P=786433
def read(f):
 with gzip.open(HERE/f,'rt')as t:return json.load(t)
def tape(typ):
 a=[None]*N;st=Counter();seen=set()
 with gzip.open(HERE/(typ+'-grid.jsonl.gz'),'rt')as f:
  for line in f:
   j,row=json.loads(line);assert j not in seen and 0<=j<128 and len(row)==512;seen.add(j)
   for k,(v,c)in enumerate(row):
    assert (v is None)==(c is not None)
    if v is not None:assert len(v)==2 and all(0<=x<P for x in v)
    st[c]+=1;a[j+128*k]=v
 assert len(seen)==128;return a,st
def project(lib,zs,order,om):
 ss,gg,*hh=zs;holder=np.zeros((3,512),np.uint32);code=lib.section(ptr(ss),ptr(gg),om,ptr(holder))
 if code:return None
 f,a,b=polyvec(holder,P)
 if f.degree()!=270 or not f.gcd(f.derivative()).is_one():return None
 d,iv,_=b.xgcd(f)
 if not d.is_one():return None
 f*=pow(int(f.leading_coefficient()),-1,P);y=(-a*iv)%f;t,u=top(ss,18,P),top(gg,15,P)
 if t.is_zero()or u.is_zero()or(t.degree()<18 and u.degree()<15):return None
 c=int(t.resultant(u))*(pow(int(t.leading_coefficient()),15-u.degree(),P)if t.degree()==18 else(-1)**(15*(18-t.degree()))*pow(int(u.leading_coefficient()),18-t.degree(),P))%P
 if not c:return None
 assert ev(polyvec(ss,P),y,f).is_zero()and ev(polyvec(gg,P),y,f).is_zero()
 return [int(f.resultant(ev(polyvec(a,P),y,f)))*pow(c,n,P)%P for a,n in zip(hh,order)]
def get():
 U=[];cs=[]
 for ty in('clock','even'):
  u,c=tape(ty);U.append(u);print('section tape',ty,[(k or 'retained',v)for k,v in sorted(c.items(),key=lambda t:str(t[0]))],flush=True)
  cs.extend(F(v,P)for v in read(ty+'-products.json.gz'))
 assert [(x is None)for x in U[0]]==[(x is None)for x in U[1]]
 return U,cs
def globalcheck(W,sec=True):
 typ=('clock','even');cap=[270*68+918*n for n in(39,40)]+[270*79+918*n for n in(43,44)]
 U,cs=get();gen,om=base(P);om0=pow(gen,(P-1)//512,P)
 with tempfile.TemporaryDirectory()as tmp:
  L=build(tmp);assert L.init(P)==0
  if sec:
   z=coeff(P,W)
   for j in range(128):
    grids=[grid(L,a,512,pow(om,128,P),pow(om,j,P))for a in z]
    for k in range(512):
     row=project(L,[a[k]for a in grids],(39,40,43,44),om0);i=j+128*k
     assert row==(None if U[0][i]is None else U[0][i]+U[1][i])
  bad=[i for i,x in enumerate(U[0])if x is None];assert len(bad)==604
  e=multiply([F([-pow(om,i,P),1],P)for i in bad],P);assert len(bad)+max(cap)<N
  es=np.empty(N,np.uint32);L.table(N,om,1,1,e.degree(),ptr(np.array(list(map(int,e)),np.uint32)),ptr(es))
  for j,z in enumerate(cs):
   ts=U[j//2];a=np.array([(0 if v is None else int(es[i])*v[j%2]%P)for i,v in enumerate(ts)],np.uint32)
   L.reverse_fft(N,om,ptr(a));t,r=divmod(F(list(map(int,a)),P),e);assert r.is_zero()and t==z and t.degree()<=cap[j]
 print('fixed projective caps, actual residue orders and degrees',[(cap[j],next(i for i,v in enumerate(z)if v),z.degree())for j,z in enumerate(cs)],flush=True)
 return cs
def final(cs):
 h=F(projected(P)[2],P)
 for z in cs:h=h.gcd(z)
 o=next(i for i,t in enumerate(h)if t);w=h.right_shift(o);fac=sorted((a.degree(),m)for a,m in w.factor()[1])
 assert (h.degree(),o,fac)==(4783,4186,[(1,4),(2,2),(4,2),(6,2),(7,3),(12,36),(15,2),(20,2),(23,2)])
 rs=[a for a,m in w.factor()[1]if a.degree()==1];assert rs==[F([131072,1],P)]and rs[0](pow(6,-1,P))==0
 print('entire affine six-projection gcd degree, origin valuation',h.degree(),o,'nonzero fibre factor degrees and multiplicities',fac,'support degree',sum(a for a,m in fac),'sole linear residue',pow(6,-1,P),flush=True)
if __name__=='__main__':
 w=make();a,_,_=alltests();final(globalcheck(w[:2]+a,'--saved-sections'not in sys.argv))
