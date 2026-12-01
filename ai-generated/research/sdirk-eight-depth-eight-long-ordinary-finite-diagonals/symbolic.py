"""Integral full long-ratio factorization and the divided rank-one chart; never cancel a raw tableau slope."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from functools import lru_cache
from flint import fmpz_mpoly_ctx as M,nmod_poly as NP
import json,os,hashlib
R=Path(__file__).resolve().parent;e=SourceFileLoader('binary',str(R.parent/'sdirk-eight-depth-eight-double-first-nonzero-second/certify.py')).load_module();q=e.q;K=M.get(('g','v'));g,v=K.gens();zero=K.constant(0);one=K.constant(1);cv=e.cv(g,q.head(g,v),5,0)
def num(P,n=3,pr=1009):
 d={}
 for (i,j),h in P.to_dict().items():d[j]=(d.get(j,0)+int(h)*pow(n,i,pr))%pr
 return NP([d.get(j,0) for j in range(max(d,default=-1)+1)],pr)
def det(i,j):
 p=cv([i],[j]);return p[0]*p[(1<<i)|(1<<j)]-p[1<<i]*p[1<<j]
def mov(c,i,j,u):
 A,B,C,D=[c[k] for k in (0,1<<i,1<<j,(1<<i)|(1<<j))];return tuple(map(list,zip(*[(-(A*z+B*x),C*z+D*x) for x,z in zip(*u)])))
def mul(a,b):
 c=[zero]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):c[i+j]+=u*v
 return c
def cub(c,U,ix):
 ans=[zero]*4
 for z,h in c.items():
  w=[h]
  for i in ix:w=mul(w,U[i][0 if z&(1<<i) else 1])
  for j,p in enumerate(w):ans[j]+=p
 return ans
def theta():
 a=([zero,one],[one,zero]);c=mov(cv([0],[2]),0,2,a);d=mov(cv([0],[3]),0,3,a);b=mov(cv([1],[3]),3,1,d);U=[a,b,c,d];f,h=cub(cv([0],[2,3]),U,[0,2,3]),cub(cv([0,1],[3]),U,[0,1,3]);T=[[zero]*3 for i in range(3)]
 for i in range(4):
  for j in range(i):
   z=f[i]*h[j]-f[j]*h[i]
   for n in range(i-j):T[i-1-n][j+n]+=z
 a,b,c=T[0];d,e0,f=T[1];i,j,k=T[2];return a*(e0*k-f*j)-b*(d*k-f*i)+c*(d*j-e0*i)
@lru_cache(None)
def factors():
 T=theta();assert tuple(T.degrees())==(204,126);unit,parts=T.factor();ans={};check=K.constant(unit);L=sum(a*(40320//e.factorial(i+1)) for i,a in enumerate(q.spin(q.head(g,v),'NNNNN',g)))
 for p,h in parts:
  assert p.factor()[1]==[(p,1)];pdeg=tuple(p.degrees());key=({(9,3):'D9',(42,18):'D42',(48,24):'D48',(7,3):'L',(1,0):'g'}.get(pdeg))
  if key is None:key=next(k for k,u in [('v',v),('v1',v-1),('v2',v-2)] if p==u)
  ans[key]=p;check*=p**h;assert h=={'g':36,'v':27,'v1':18,'v2':9,'L':6,'D9':4,'D42':1,'D48':1}[key]
 assert len(ans)==8 and T==check and L%ans['L']==zero and (L//ans['L']).degrees()==(0,0)
 return ans,unit

def rank9(fs):
 D=fs['D9'];a,b=cv([0],[2]),cv([1],[3]);u=2*a[1]+(g-1)*a[5];w=3*a[5];A0=w*b[0]-u*b[8];A1=w*b[2]-u*b[10]
 assert (det(0,2)%D).is_zero() and A1.is_zero() and not (A0%D).is_zero()
 # finite actual d satisfying u+w d=0 cannot satisfy u_B+z_B b: its constant survives in this component.
 P=(-a[0],a[1]);pr=1009
 sites=[]
 for t,m in num(D).factor()[1]:
  assert t.degree()==1 and m==1;vv=-int(t[0])*pow(int(t[1]),-1,pr)%pr;at=lambda y:int(num(y)(vv));assert at(w) and at(A0) and at(a[1]);d=NP([0,1],pr);I=NP([1],pr);b0=at(b[0])+at(b[8])*d;b1=at(b[2])+at(b[10])*d;C=[(I*at(P[0]),I*at(P[1])),(-b0,b1),(3*d+2,2*I),(d,I)]
  def ev(h,ids):
   z=NP([],pr)
   for t,y in h.items():
    a=at(y)
    for j in ids:a*=C[j][0 if t&(1<<j) else 1]
    z+=a
   return z
  f=ev(cv([0],[2,3]),[0,2,3]);h=ev(cv([0,1],[3]),[0,1,3]);assert (f.degree(),h.degree())==(1,2) and f.gcd(h)==1
  sites.append((vv,at(w),at(A0),list(map(int,f)),list(map(int,h))))
 return sorted(sites)
def encoded(fs,unit):return {'unit':str(unit),'factors':{k:[[int(i),int(j),str(c)] for (i,j),c in sorted(f.to_dict().items())] for k,f in sorted(fs.items())}}
if __name__=='__main__':
 f,u=factors();X=encoded(f,u);j=json.dumps(X,sort_keys=True,separators=(',',':'))+'\n';p=R/'factors.json'
 if os.environ.get('RK8_EMIT')=='1':p.write_text(j)
 else:assert p.read_text()==j
 print('original full Theta factorization bidegree (204,126), irreducibles',sorted((k,tuple(z.degrees())) for k,z in f.items()));print('original singular-map condition, both retained alternate source charts; degree-1/2 coprime controls',rank9(f))
