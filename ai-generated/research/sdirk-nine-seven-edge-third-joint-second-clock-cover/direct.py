"""Literal seven-site quartics in independently split fourth fields; direct Poisson product, not truncated norms."""
from original import here,dataset,PL
def evaluate(A,x):return [[[[int(t(x))for t in d]for d in c]for c in r]for r in A]
from poisson import matrix,P,M
from flint import fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
from itertools import combinations
from math import prod
import gzip,json,importlib.util
sp=importlib.util.spec_from_file_location('prior_literal_pencil',here.parent/'sdirk-nine-seven-edge-third-free-second-clock-finite/direct.py');l=importlib.util.module_from_spec(sp);sp.loader.exec_module(l)
def determinant(z):
 a=[r[:]for r in z];one=a[0][0]**0;d=one
 for i in range(5):
  j=next((j for j in range(i,5)if a[j][i]!=0),None)
  if j is None:return 0*one
  if i!=j:a[i],a[j]=a[j],a[i];d=-d
  y=a[i][i];d*=y
  for j in range(i+1,5):
   v=a[j][i]/y
   for k in range(i+1,5):a[j][k]-=v*a[i][k]
 return d
def run(p,qp,up,A,Q):
 d=json.loads(gzip.decompress((here/('projection-'+str(p)+'.json.gz')).read_bytes()));z0=2;F=evaluate(A,z0);M0,N=l.fill(p,F);a=int(N.det());assert a;C=-(M0*N.inv());D=C.charpoly();assert D.degree()==60 and D.gcd(D.derivative()).is_one();ex=sorted(set(tuple(v.count(i)for i in range(3))for v in __import__('itertools').combinations_with_replacement(range(3),4)));idx=lambda j,e:15*j+ex.index(e);inds=[idx(2,(4,0,0)),idx(2,(3,1,0)),idx(2,(3,0,1)),idx(3,(4,0,0))]
 seed=M(1,60,[j**3+13*j+7 for j in range(60)],p);s=seed;vs=[[int(s[0,j])]for j in inds]
 for k in range(1,60):
  s=s*C+int(D[60-k])*seed
  for v,i in zip(vs,inds):v.append(int(s[0,i]))
 ys=[P(v[::-1],p)for v in vs];YY=[1]*6;deg=0
 for f,n in D.factor()[1]:
  K=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');at=lambda v:K(list(map(int,v%f)));Y,e1,e2,l3=map(at,ys);assert Y!=0;pi,sm,beta=e1/Y,-e2/Y,l3/Y;code=lambda a:list(map(int,a.polynomial()));L,tau,r,s,ext=l.l.fields(p,dict(f=list(map(int,f)),s=code(sm),v=code(pi)));b=l.L.ev(code(beta),tau);m=l.L.Model(L,p,qp);z=L(z0);out=[]
  for rr,ss in ((r,s),(s,r)):
   hd=l.old.prefix(m,z,rr,ss);hs,w,f3,cols,mods,D0,Y0=hd;S=[tau,-Y0,D0];W,_=l.old.reads(m,hd,tau);r4=m.card(4,hs[:5])+[m.zero]*2;rows=[];whole=[m.zero]*5;o=hs[:5];uc=prod(o[-1]-h for h in o[:4]);sc=m.mu(4,l.L.fac(o[:4]))/m.mm[7][0]
   for i,h in enumerate(hs):
    ell=m.I-h;ll=l.L.ev(m.L[2],ell);sw=l.L.ev(S,h);t=4*ell*W[i]+b*((ell-4)*W[i]-3*sw*w[i]);v=(2*ell-(ell-4)*ll)*W[i]+3*ll*sw*w[i];dd=2*ell*(2*ll+b);w0=[v,ell*v,ell**2*v,dd*sw*r4[i]-l.L.ev(m.L[4],ell)*t,(cols[-1][i]-l.L.ev(m.L[4],h))*t];whole=[a+d0 for a,d0 in zip(whole,w0)]
    if i<5:
     c=uc if i==4 else uc*prod(h-o[j]for j in range(4)if i!=j);g=z-o[-1]if i<3 else sc if i==4 else m.one;rows.append([a*c*(h-rr)*(h-ss)/g for a in w0])
   rows.append(whole);cou=[determinant([rows[i]for i in ix])for ix in combinations(range(6),5)];out.append(cou)
  assert out[0]==out[1];QQ=evaluate(Q,z0);es=[m.one,r*s,-r-s];f1=lambda row:[sum(e*(a+tau*c)for e,(a,c)in zip(es,v))for v in row];qs=l0=[f1(v)for v in QQ];exm=[k[:3]+[k[3]+b*k[4],k[5]+b*k[6]]for k in qs];assert [determinant([exm[i]for i in ix])for ix in combinations(range(6),5)]==out[0]
  # Norm over the tau field, not twice over the optional quadratic split.
  for j,rr in enumerate(out[0]):
   nn=rr**((p**f.degree()-1)//(p-1));n0=list(map(int,nn.polynomial()));assert len(n0)<=1;YY[j]=YY[j]*(n0[0]if n0 else 0)%p
  deg+=f.degree()
 const=pow(a,5,p)*pow(int(matrix(p,F,'E0').det()),5,p)*pow(int(matrix(p,F,'L2').det()),2,p)%p;assert deg==60 and [(c*const)%p for c in YY]==[int(P(v,p)(z0))for v in d]
 print('literal strict prefix/F4, all seven quartic rows, both fourth assignments, six complete Poisson products on all 60 tau degrees',p,flush=True)
if __name__=='__main__':
 for args,(A,Q)in zip(PL,dataset(False)):run(*args,A,Q)
