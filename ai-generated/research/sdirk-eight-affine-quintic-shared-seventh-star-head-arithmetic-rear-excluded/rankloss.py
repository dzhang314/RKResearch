from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from collections import Counter
from math import prod
def hor(cs,x):
 z=x*0
 for a in list(cs)[::-1]:z=z*x+a
 return z
def normres(a,b):
 if not b.degree():return b[0]**a.degree()
 if b.is_zero():return a[0]*0
 q=a%b
 return (-1)**(a.degree()*b.degree())*b.leading_coefficient()**(a.degree()-q.degree())*normres(b,q)
def extend(F,P,p,fac):
 d=fac.degree()
 if d==1:return F,P,lambda t:t,-fac[0]/fac[1]
 Z=fq_default_ctx(p,F.degree()*d);R=fq_default_poly_ctx(Z);q=R(list(map(int,F.modulus().coeffs()))).roots()[0][0];tr=lambda t:hor(list(map(int,t.to_list())),q);oo=R([tr(c) for c in fac.coeffs()]).roots();assert len(oo)==d;return Z,R,tr,oo[0][0]
def run(p,A,direct_check=None):
 B=(4-A)%p;pi=nmod_poly([1,-20,180,-840,1400],p);ct=Counter();rows=[]
 for fg,ng in pi.factor()[1]:
  assert ng==1;n=fg.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fg.coeffs()))));P=fq_default_poly_ctx(F);g=F.gen();rr=P.gen();a=(F(A)-1)/2;b=(F(B)-1)/2;L=lambda z:hor([1,-20,90,-140,70],z)/70
  def kernel(t,be,one):
   f=lambda z:[one,z-one/2,z*z-z+one/6,z**3-3*z*z/2+3*z/5-one/20];return sum((h*j*k for h,j,k in zip(f(t),f(be),(1,12,180,2800))),be*0)
  assert a*L(g*B)==b*L(g*A);rc=a*kernel(g*B,rr,F(1))-b*kernel(g*A,rr,F(1));assert rc.degree()==3
  for fr,nr in rc.factor()[1]:
   Z,R,tr,be=extend(F,P,p,fr);gg=tr(g);u=R.gen();Y=(1-be)/gg;pa=2*u*u*(u-1);pb=-2*u*(u-2)*(2*u-1);pc=(u-2)*(u-1)**2;G=3*pa*(Y-1)+pb*(3*Y*Y/2-3*Y)+pc*(Y**3-3*Y**2);ct['holes',nr,G.degree()]+=n*fr.degree()
   assert nr==1 and G.degree()==3
   for fu,nu in G.factor()[1]:
    assert nu==1
    W,S,i,h=extend(Z,R,p,fu);ga,beta=i(gg),i(be);a0=(W(A)-1)/2;b0=(W(B)-1)/2;x=1-ga;c=x-ga*h;d=x-2*ga*h;k=1+2*h-h*h;ah=-2+h+4*h*h-h**3;aj=2+3*h-12*h*h+4*h**3
    K=lambda t:kernel(t,beta,W(1));phi=lambda f:ah*f(d)+2*aj*f(c)-k*aj*f(x);ll,kk=L(ga*A),K(ga*A);fl,fk=phi(L),phi(K);D=ll*fk-kk*fl;X=S.gen();H=a0*(fk*L(X)-fl*K(X));sites=[ga*A,ga*B,x,c,d];guard=[ga,k,ah,aj,D,fl,fk,H(beta),L(beta),prod((t-z for i,t in enumerate(sites) for z in sites[:i]),start=W(1))]
    bad=[i for i,z in enumerate(guard) if z.is_zero()]
    assert not bad and all(not (t-beta).is_zero() for t in sites)
    assert H(ga*A)==D*a0 and H(ga*B)==D*b0
    if direct_check is not None:
     # Independent monic recovery from the rear alone, then one original head amplitude rescales it.
     C=L(X)-fl*K(X)/fk;e=C(ga*A)/a0;assert not e.is_zero() and C(ga*B)==b0*e;direct_check(W,S,ga,beta,h,W(A),W(B),C,e);rows.append((n*fr.degree()*fu.degree(),1));continue
    rho=(k*(X-c)*H(x)+(x-X)*H(c))/(k*(x-c));Q=(X-beta)*L(X);vals=[rho(t)/H(t) for t in sites[:2]]+[W(1),1/k,-ah/(k*aj)]
    V=S.zero()
    for j,t in enumerate(sites):V+=Q(t)*vals[j]*prod(((X-z)/(t-z) for i,z in enumerate(sites) if j!=i),start=S.one())
    raw=H*V-rho*Q;Bb,rm=divmod(raw,prod((X-t for t in sites),start=S.one()));assert rm.is_zero();Ef,rm=divmod(hor(H.coeffs(),ga*X)+D*(X**3-9*X**2+18*X-6)/8,(X-A)*(X-B));assert rm.is_zero() and Ef.degree()==2;cd=Ef.gcd(hor(Bb.coeffs(),ga*X));ct['genuine fourth',nu,Bb.degree(),cd.degree()]+=n*fr.degree()*fu.degree();assert (Bb.degree(),cd.degree())==(3,0);w=int(normres(Ef,hor(Bb.coeffs(),ga*X)).norm());assert w;rows.append((n*fr.degree()*fu.degree(),w))
 assert sum(d for d,v in rows)==36;print('complete alternate rank-loss calibration',p,A,sorted(ct.items(),key=str),flush=True);return rows
