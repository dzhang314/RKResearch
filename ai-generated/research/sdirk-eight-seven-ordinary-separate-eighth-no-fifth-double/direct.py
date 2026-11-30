"""Independent literal shape minors and signed quadrature; scalar height determinants at two further primes."""
from fifth import *
import importlib.util
sp=importlib.util.spec_from_file_location('singleton_terminal_direct',Path(__file__).resolve().parent.parent/'sdirk-eight-seven-ordinary-separate-eighth-no-terminal-double/direct.py');L0=importlib.util.module_from_spec(sp);sp.loader.exec_module(L0)
from raw import L,full
def raw(fr,p,v,u,K,W,t,s,y):
 u,t,s,y=map(K,(u,t,s,y));U=1+t;A=K(2+2*v);B=K(2-2*v if fr=='star' else 3+4*v);pp=[A,B,s,y,t-u,t];mask=[*pp,t-2*u]
 if U.is_zero() or any(a==b for a,b in itertools.combinations(mask,2)):return
 f=full(K,W,v,fr,1/U,*pp[:4])
 if f is None:return
 q,hs,_,*_=f;wts=(41,216,27,272,27,216,41);mm=[[K(0),K(0)] for _ in range(7)]
 for j,w in enumerate(wts):
  x=K(j)/6;z=[U*x-e for e in pp]
  for idx in (0,1,2,3,5,6):
   fun=K(w)*L.prod(K(1),[a for k,a in enumerate(z) if k+1!=idx])/840;mm[idx][0]+=fun;mm[idx][1]+=x*fun
 m,mn=mm[0];ww=[m*b-mn*a for a,b in mm[1:]];ha,hb,h4=hs;ga=B-A;vhat=[(B-z)*ha*ww[0]+(z-A)*hb*ww[1] for z in pp];E=(s-A)*(s-B);F=(ga*h4*ww[2]-vhat[2])/(E*U);kap=1+2*u-u*u
 ls=[U**4*L.leg(z/U)[0] for z in pp];ks=[U**6*L0.kern(z/U,y/U) for z in pp];G=L.det(K,[[ls[j],ks[j],hs[j]*vhat[j]] for j in range(3)])/(E*U);T=(2*vhat[4]*ww[5]-kap*vhat[5]*ww[4])/U**2
 M=[[ls[j],ks[j],-hs[j],-pp[j]*hs[j]] for j in range(3)];c=[(-1)**j*L.det(K,[[a for k,a in enumerate(row) if k!=j] for row in M]) for j in range(4)];b=[c[0]*ls[j]+c[1]*ks[j] for j in (4,5)];a=[c[2]+c[3]*pp[j] for j in (4,5)];S=ga*ha*hb*(2*b[0]*a[1]-kap*b[1]*a[0])/E**2
 return list(map(int,(U**4*q,F,G,T,S)))
def array(fr,p,v,u):
 K=fq_default_ctx(p,1);W=fq_default_poly_ctx(K);R=nmod_mpoly_ctx.get(('t','s','y'),p);dd=[{} for _ in range(5)];xs=[];tabs=[];interp=L0.interp
 A=(2+2*v)%p;B=(2-2*v if fr=='star' else 3+4*v)%p
 for t in range(85):
  if t in [(h+j*u)%p for h in (A,B) for j in range(3)]:continue
  ys=[];zz=[]
  for s in range(80):
   if s in (A,B,t,(t-u)%p,(t-2*u)%p):continue
   zs=[];evs=[]
   for y in range(80):
    val=raw(fr,p,v,u,K,W,t,s,y)
    if val is None:continue
    evs.append(val);zs.append(y)
    if len(zs)==9:break
   if len(zs)!=9:continue
   pol=[interp(p,zs[:7],[z[k] for z in evs[:7]]) for k in range(5)];assert all([int(a(y)) for a in pol]==b for y,b in zip(zs[7:],evs[7:]));ys.append(s);zz.append(pol)
   if len(ys)==7:break
  if len(ys)!=7:continue
  vals=[[interp(p,ys[:5],[int(z[k][j]) for z in zz[:5]]) for j in range(7)] for k in range(5)];assert all(int(vals[k][j](s))==int(z[k][j]) for k in range(5) for j in range(7) for s,z in zip(ys[5:],zz[5:]));xs.append(t);tabs.append(vals)
  if len(xs)==24:break
 assert len(xs)==24
 for k,j,l in itertools.product(range(5),range(7),range(5)):
  f=interp(p,xs[:22],[int(m[k][j][l]) for m in tabs[:22]]);assert all(int(f(t))==int(z[k][j][l]) for t,z in zip(xs[22:],tabs[22:]))
  for t,a in enumerate(f.coeffs()):
   if a:dd[k][t,l,j]=int(a)
 res=[R.from_dict(z) for z in dd];assert res==[modxyz(z,p,v,u) for z in shape(fr)];print('all literal fifth-double parents from direct stage taps, exact quadrature and the three by four null minors',fr,p,v,u,flush=True);return res
def detbin(a,b):
 n,m=len(a)-1,len(b)-1;o=a[0]*0;unit=o+1;rows=[[o]*j+a+[o]*(m-j-1) for j in range(m)]+[[o]*j+b+[o]*(n-j-1) for j in range(n)];ds={0:unit}
 for row in rows:
  ns={}
  for used,d in ds.items():
   for j,x in enumerate(row):
    if x and not used&(1<<j):
     ix=used|1<<j;ns[ix]=ns.get(ix,o)+(-1)**((used>>(j+1)).bit_count())*d*x
  ds=ns
 return ds[(1<<(m+n))-1]
def prove(fr,p,v,u,pol):
 q,*ls=pol;R=nmod_mpoly_ctx.get(('t','s'),p);th,x=R.gens();X=nmod_poly([0,1],p)
 def cy(z):
  return [R.from_dict({(t,s):a for (t,s,y),a in z.to_dict().items() if y==j}) for j in range(z.degrees()[2]+1)]
 m=cy(q);ds=[cy(z) for z in ls]
 if fr=='arithmetic':arr=[(fr,[detbin(m[::-1],z[::-1]) for z in ds])]
 else:
  a=(3*x-1)*pow(2,-1,p);h=m[2];c=-m[1]-h*a;assert m[0]==c*a;arr=[]
  for law,n,h0 in (('alternate',a,th**0),('cubic',c,h)):
   arr.append((law,[sum(z[j]*n**j*h0**(len(z)-j-1) for j in range(len(z))) for z in ds]))
 for law,planes in arr:
  f,g,t,s=planes;P=L0.sylpoly(f,t,p);B=L0.sylpoly(f,g,p)+L0.sylpoly(f,s,p);o,e,k,j=DEG[law];h=X**4-16*X**3+126*X**2-536*X+1001;paid,rem=divmod(P,(X+1)**e*h**k);assert rem.is_zero();P0,C0=verify(law,p,v,u,planes)
  assert B==C0 and P0==paid*mqp(height(law)[1],p) and paid.gcd(B)==1;print('new numerical Sylvesters for primary and both companion terms, 3 height holdouts each',law,p,v,u,paid.degree(),B.degree(),flush=True)
if __name__=='__main__':
 for p,v,u in ((65521,181,34073),(65519,4860,16708)):
  for v0 in (v,p-v):
   for fr in ('star','arithmetic'):prove(fr,p,v0,u,array(fr,p,v0,u))
