"""Rebuild the whole signed masked and literal fifth resultant from trial stage values, then use rank minors only."""
from lateone import *
from literal import L,early,integral
def pegs(fr,i,e,F,v,u,th,z):
 a=F(2+2*v);b=F(2-2*v if fr=='star' else 3+4*v);t=(a,b)[i]+e*u if i<2 else th;s=th if i<2 else (t-e*u if i==2 else z);y=t-e*u if i==3 else z;return t,[a,b,s,y,t-(1-e)*u,t-2*u]
def fiber0(fr,i,e,p,v,u,F,W,th):
 ds=[];U0=1+pegs(fr,i,e,F,v,u,th,F(0))[0]
 if U0.is_zero():return None
 for k in range(24):
  z=F(k);t,pe=pegs(fr,i,e,F,v,u,th,z);U=1+t
  if any(a==b for a,b in itertools.combinations(pe,2)):continue
  te=early(F,W,v,fr,1/U,*pe[:4])
  if te is None:continue
  def mask(x,c=None):return L.prod(F(1),[U*x-j for k,j in enumerate(pe) if k!=c])
  m0,m1=[integral(F,lambda x:x**k*mask(x)) for k in (0,1)];a,b=[j for j in range(3) if j!=i][:2];hs=te[1];ws=[]
  for j in (a,b):ws.append(integral(F,lambda x:(m0*x-m1)*mask(x,j)))
  h=hs[a]*(pe[b]-pe[-1])*ws[0]-hs[b]*(pe[a]-pe[-1])*ws[1];ds.append((z,U**4*te[0],h))
  if len(ds)==5:break
 if len(ds)!=5:return None
 X=W.gen();o=[L.ips(X,[r[0] for r in ds[:3]],[r[j] for r in ds[:3]]) for j in (1,2)];assert all(all(f(q[0])==q[k] for k,f in enumerate(o,1)) for q in ds[3:]);return o
def parent(fr,i,e,p,v,u):
 F=fq_default_ctx(p,1);W=fq_default_poly_ctx(F);X=W.gen();n=10 if i<2 else (32 if fr=='star' else 34);ds=[]
 for k in range(n+25):
  z=F(k);f=fiber0(fr,i,e,p,v,u,F,W,z)
  if f is None:continue
  a,b=([z[2],z[1],z[0]] for z in f);zero=F(0);M=[a+[zero],[zero]+a,b+[zero],[zero]+b];ds.append((z,L.det(F,M)))
  if len(ds)==n+4:break
 assert len(ds)==n+4;H=L.ips(X,[r[0] for r in ds[:n+1]],[r[1] for r in ds[:n+1]]);assert H.degree()==n and all(H(z)==a for z,a in ds[n+1:]);hh=nmod_poly(list(map(int,H.coeffs())),p);pad=nmod_poly([-(2-2*v if fr=='star' else 3+4*v) if i==0 else -(2+2*v) if i==1 else 1,1],p);h0,rem=divmod(hh,pad**2);assert rem.is_zero() and h0==modrr(source(fr,i,e)[0],p,v,u);return h0
def site(fr,i,e,p,v,u,F,W,g,pe):
 f,hs,h5=early(F,W,v,fr,g,*pe[:4]);assert f.is_zero() and h5 is not None;hh=hs+[h5];pp=[g*x for x in pe];qs=[j for j in range(4) if j!=i];score=F(1)
 def mask(x,j=None):return L.prod(F(1),[x-a for k,a in enumerate(pp) if k!=j])
 assert all(integral(F,lambda x:x**j)==F(1)/(j+1) for j in range(8));mr=[integral(F,lambda x:x**k*mask(x)) for k in (1,0)]
 rows=[mr]
 for j,k in itertools.combinations(qs,2):rows.append([integral(F,lambda x:x**n*(hh[j]*(pp[k]-pp[-1])*mask(x,j)-hh[k]*(pp[j]-pp[-1])*mask(x,k))) for n in (1,0)])
 hit=next((L.det(F,[a,b]) for a,b in itertools.combinations(rows,2) if not L.det(F,[a,b]).is_zero()),None);assert hit is not None;return hit
if __name__=='__main__':
 for p,v,u in ((65521,181,34073),(65519,4860,16708)):
  for fr in ('star','arithmetic'):
   for w in (v,p-v):
    for i,e in itertools.product(range(4),(0,1)):run(fr,i,e,p,w,u,parent(fr,i,e,p,w,u),fiber0,site)
    print('late ordinary copy, entire raw paid projection and actual remaining three-singleton moment rank from trial taps and quadrature',p,w,u,fr,flush=True)
