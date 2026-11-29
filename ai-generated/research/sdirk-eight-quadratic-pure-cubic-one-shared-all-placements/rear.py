"""Full integral head reduction and genuine, rank-guarded ordinary terminal reconstruction."""
from source import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
def base(f,p,V,W):
 d={}
 for (y,s,g,v,w),h in f.to_dict().items():
  k=y,s,g;d[k]=(d.get(k,0)+int(h.p)*pow(int(h.q),-1,p)*pow(V,v,p)*pow(W,w,p))%p
 return d
def rec(K,P,G,S,Y0,front,i,p,vt,ww,alt=False):
 # Fq completion of explicitly classified fifth heads. Return certified failures or obstruction codes.
 X=P.gen();one=K.one();zero=K.zero();r=[one/2,(5+K(ww))/10,(5-K(ww))/10][i];a=K(2+vt);b=K(2-vt if front=='star' else 3+2*vt);m=zero if front=='star' else (1+3*K(vt))/2;ha=(a-1)/2;hb=(b-1-m)/2
 x=1-G;pegs=[G*a,G*b,G*S,G*Y0]
 Q=lambda z:z*z+(r-K(3)/2)*z+r*r-K(3)*r/2+K(3)/5
 # Same T normalization as S=L3, with the true possible hole r.
 L=lambda z:((G*b-z)*(Q(G*a)/ha)+(z-G*a)*(Q(G*b)/hb))/(G*(b-a))
 l4=lambda z:z**4-2*z**3+K(9)/7*z*z-K(2)/7*z+K(1)/70
 def ip(nodes,vals):
  a=P.zero()
  for j,z in enumerate(nodes):
   f=P.one();d=one
   for k,h in enumerate(nodes):
    if k!=j:f*=X-h;d*=z-h
   a+=f*(vals[j]/d)
  return a
 H0=(X-r)*L(X)**2*l4(X)
 def ip_alt(nodes,val):
  f=P.zero();pad=P.one()
  for z,h in zip(nodes,val):f+=pad*((h-f(z))/pad(z));pad*=X-z
  return f
 def unit3(f,a,b):
  # Full norm, no empirical rank or leading-degree inference.
  for n in range(4):
   z=(a+n*b)%f;cols=[(X**j*z)%f for j in range(3)]
   det=sum((cols[0][j]*(cols[1][(j+1)%3]*cols[2][(j+2)%3]-cols[1][(j+2)%3]*cols[2][(j+1)%3]) for j in range(3)),zero)
   if det!=zero:return int(det.norm())%p
  raise ArithmeticError('no unit linear combination in the cubic')
 out=[];acc=1
 for mask in range(4):
  v=[z for j,z in enumerate(pegs) if j!=mask]+[x]
  bad=any(v[j]==v[k] for j in range(4) for k in range(j)) or any(Q(z)==zero for z in v)
  if bad:out.append('pivot');continue
  R=(ip_alt if alt else ip)(v,[-z0 for z0 in (H0(z)/Q(z) for z in v)]);d7=H0+Q(X)*R
  if d7.degree()!=7:out.append('degree');continue
  det=d7
  for z in v:det,rr=divmod(det,X-z);assert not rr
  assert det.degree()==3
  # c=terminal penultimate is different from the 4 true pegs, so the source-reduced cubic remains necessary.
  # Ordinary eighth is distinct from those pegs if not hole. If hole r then its clock is fixed without division.
  cc=X;u=(x-X)/G;k=1+2*u-u*u
  vv=[]
  for name,d in [('s',x-G*(2-u)),('a',x-2*G*u)]:
   T0=det(d) # true ordinary nonhole 8 would also be one of the remaining 3 nodes.
   F=((2-u)*Q(cc)*L(d)*L(x)-u*Q(d)*L(cc)*L(x)+(2*u-2)*k*Q(x)*L(cc)*L(d) if name=='s' else (-2+u+4*u*u-u**3)*Q(d)*L(cc)*L(x)+(2+3*u-12*u*u+4*u**3)*(2*Q(cc)*L(d)*L(x)-k*Q(x)*L(cc)*L(d)))
   # As second possibility actual eighth can be the unique hole, h(d)=0 not Q(d)/L(d).
   FH=((2-u)*Q(cc)*L(x)+(2*u-2)*k*Q(x)*L(cc) if name=='s' else (2+3*u-12*u*u+4*u**3)*(2*Q(cc)*L(x)-k*Q(x)*L(cc)))
   g1=det.gcd(T0).gcd(F);g2=det.gcd(d-r).gcd(FH)
   if not alt:acc=acc*unit3(det,T0,F)*unit3(det,d-r,FH)%p
   vv.append((g1.degree(),g2.degree()))
  out.append(vv)
 return out,acc
def go(front,i,p=1129,V0=406):
 F,U,E,F5,N=build(front,i);w0=next(k for k in range(p) if (k*k-15)%p==0);v0=V0;data=list(map(lambda f:base(f,p,v0,w0),(F,U,E,F5,N)))
 return fibers(front,i,p,v0,w0,data,N.degrees()[2])
def fibers(front,i,p,v0,w0,data,degree,alt=False):
 nf,nu,ne,n5,nn=data;P0=lambda z:nmod_poly(z,p);ng=P0([nn.get((0,0,j),0) for j in range(degree+1)])
 assert ng.degree()==degree and ng.gcd(ng.derivative())==1
 assert (v0*v0-2)%p==0 and (w0*w0-15)%p==0
 cnt=weighted=0;fx=ng.factor()[1];crt=P0([])
 for fac,n in fx:
  local=1;d=fac.degree();K=fq_default_ctx(p,4*d,'h');C=fq_default_poly_ctx(K); roots=C([K(int(a)) for a in fac.coeffs()]).roots();assert len(roots)==d;G=roots[0][0]
  def ev(f,ks=None):
   aa={}
   for (yy,ss,gg),q in f.items():
    j=ss if ks is None else yy;aa[j]=aa.get(j,K.zero())+q*G**gg*(ks**ss if ks is not None else K.one())
   return C([aa.get(j,K.zero()) for j in range(max(aa)+1)])
  f=ev(nf);assert f.degree()==2;gg=f.gcd(ev(n5));ss=gg.roots();assert sum(e for k,e in ss)==gg.degree()
  for sv,_ in ss:
   a,b=ev(nu,sv),ev(ne,sv);assert max(a.degree(),b.degree())==2
   vv=a.gcd(b);yr=vv.roots();assert sum(e for k,e in yr)==vv.degree()
   for yy,_ in yr:
    out,sel=rec(K,C,G,sv,yy,front,i,p,v0,w0,alt);local=local*sel%p;bad=[(k,v) for k,v in enumerate(out) if v!=[(0,0),(0,0)]]
    assert not bad,(front,i,p,d,str(G),str(sv),str(yy),bad)
    cnt+=1;weighted+=d
  assert local
  block=ng//fac;dd,ib,iq=(block%fac).xgcd(fac);assert dd==1
  crt=(crt+local*block*ib)%ng
 if not alt:
  from hashlib import sha256
  dd,uf,vf=ng.xgcd(crt);assert dd==1 and ng*uf+crt*vf==1
  seq=[[int(z) for z in v.coeffs()] for v in (ng,crt,uf,vf)];dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
  print('complete norm-product CRT Bezout',front,i,p,'degrees/LC',[(len(z)-1,z[-1]) for z in seq],'digest',dig,flush=True)
  assert dig=={('star', 0, 1129): '67f0fb96d18f6ded09e864ae953b16467674e55cf7aeb1ab150d483c21d3d2a0', ('star', 1, 1129): '26791e6f68e0953359d928de7000cc3b127fca74d7d61cce91d69667f1a44b37', ('arithmetic', 0, 1129): 'f2c85c54e522ff4acf5956fb0dab29879d37f0ce19cb13e3a7255d1675e7d070', ('arithmetic', 1, 1129): 'cb76a84346a50ca349684a340579d352c50a68c75f63a7b15087b3cf3a944250', ('star', 0, 719): 'ff42060833720652aa525457319ef7496351b97e2ca2527fa5b2cb5c3afb51b7', ('star', 1, 719): '7058181d261bb4af491dc826b2d9987a38773a0768b433da016041cd79c53ab3', ('arithmetic', 0, 719): '6eddc78083d7610fc7f141151e3912718ebc0fd1cd525f790fe997f624ee6627', ('arithmetic', 1, 719): 'e0bbb836f23f11b0315739aa6f1405962498558c8d4bdbfa3ddb0d1b3a132f79'}[front,i,p]
  if p==1129:
   from ast import literal_eval
   from pathlib import Path
   raw=(Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8PureCubicOneSharedAllPlacements.lean').read_text()
   tag=front+('Center' if not i else 'Outer')
   vv=next(z.split(' := ')[1] for z in raw.splitlines() if z.startswith('private def '+tag+' : List (List Nat) := '))
   assert literal_eval(vv)[:4]==seq
 print('ALL front/Gauss/root fibers',front,i,'split place',p,v0,w0,'gamma factors',len(fx),'split (s,y) representatives',cnt,'weighted head triples',weighted,'regular determinant fits',cnt*4,'complete terminal checks',cnt*16,flush=True)
 return cnt,weighted
if __name__=='__main__':
 for p,v in ((1129,406),(719,395)):
  for front,i in product(('star','arithmetic'),range(2)):go(front,i,p,v)
