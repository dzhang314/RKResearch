"""Direct uncalibrated degree-32/33 projection, true full-grade correction at infinity, singleton rank comparisons."""
from earlyclock import *
from literalrows import L,integral,full
def h4(F,A,B,s):
 def r(z):a,b,c=L.ord3(s,z);return c-(A+B)*b+A*B*a
 return -r(F(0))/(r(F(1))-r(F(0)))
def fiber(fr,loc,p,v,u,F,W,th):
 U=1+th;A=F(2+2*v);B=F(2-2*v if fr=='star' else 3+4*v);ds=[]
 if U.is_zero():return None
 n=2 if loc==4 else 3
 for k in range(25):
  z=F(k);s,y=(th-2*u,z) if loc==4 else (z,th-2*u);rows=full(F,W,v,fr,1/U,A,B,s,y)
  if rows is None:continue
  q,_,_,a,t,b=rows;oo=[q*U**4] if loc==4 else [q*U**4,U**4*a,U**4*t,b];ds.append((z,oo))
  if len(ds)==n+3:break
 if len(ds)!=n+3:return None
 X=W.gen();ps=[L.ips(X,[r[0] for r in ds[:n+1]],[r[1][j] for r in ds[:n+1]]) for j in range(len(ds[0][1]))];assert all([q(x) for q in ps]==yy for x,yy in ds[n+1:]);return ps
def parent(fr,loc,p,v,u):
 F=fq_default_ctx(p,1);W=fq_default_poly_ctx(F);X=W.gen();A=F(2+2*v);B=F(2-2*v if fr=='star' else 3+4*v)
 if loc==4:
  ts=[F(j) for j in range(7)];ds=[h4(F,A,B,t-2*u) for t in ts];f=L.ips(X,ts[:4],ds[:4]);assert all(f(t)==a for t,a in zip(ts,ds));return nmod_poly(list(map(int,f.coeffs())),p),None
 def syl(a,b):
  z=F(0);s=[a[k] for k in (2,1,0)];t=[b[k] for k in (3,2,1,0)];M=[[z]*i+s+[z]*(2-i) for i in range(3)]+[[z]*i+t+[z]*(1-i) for i in range(2)];return L.det(F,M)
 ds=[]
 for i in range(70):
  t=F(i);q=fiber(fr,loc,p,v,u,F,W,t)
  if q is None:continue
  ds.append((t,[syl(q[0],q[1]),syl(q[0],q[2])]))
  if len(ds)==37:break
 assert len(ds)==37;o=[]
 for j,n in enumerate((32,32 if fr=='star' else 33)):
  f=L.ips(X,[r[0] for r in ds[:n+1]],[r[1][j] for r in ds[:n+1]]);assert f.degree()==n and all(f(t)==aa[j] for t,aa in ds[n+1:]);o.append(nmod_poly(list(map(int,f.coeffs())),p))
 return tuple(o)
def site(fr,loc,p,v,u,F,W,g,ps):
 A,B,s,y=ps[:4];q,hs,h5,a,t,_=full(F,W,v,fr,g,A,B,s,y);assert q.is_zero()
 if loc==4:assert hs[2].is_zero() and h5 is not None
 else:assert a.is_zero() and t.is_zero();h5=F(0)
 hh=hs+[h5];es=[g*z for z in ps];ir=loc-2;r=es[ir]
 def mask(x,j=None):return L.prod(F(1),[x-h for k,h in enumerate(es) if k!=j])
 assert all(integral(F,lambda x:x**k)==F(1)/(k+1) for k in range(8));m=[integral(F,lambda x:x**j*mask(x)) for j in (1,0)];out=F(1)
 for i,j in itertools.combinations([k for k in range(4) if k!=ir],2):
  row=[integral(F,lambda x:x**n*(hh[i]*(es[j]-r)*mask(x,i)-hh[j]*(es[i]-r)*mask(x,j))) for n in (1,0)];out*=L.det(F,[m,row])
 assert not out.is_zero();return out
if __name__=='__main__':
 for p,v,u in ((65521,181,34073),(65519,4860,16708)):
  for fr in ('star','arithmetic'):
   for z in (v,p-v):
    for loc in (4,5):run(fr,loc,p,z,u,parent(fr,loc,p,z,u),fiber,site)
    print('early eighth copy, literal stage reads with original projection and all three actual pair minors',p,z,u,fr,flush=True)
