"""Independent direct head and rear laws, degree-nine scalar interpolation at six physical pegs, and literal fifth taps."""
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from math import lcm,prod
from flint import nmod_mpoly_ctx

from itertools import product
from collections import Counter
def hor(cs,z):
 y=z*0
 for c in list(cs)[::-1]:y=y*z+c
 return y
def solve(M):
 M=[r[:] for r in M];n=len(M)
 for i in range(n):
  j=next(j for j in range(i,n) if not M[j][i].is_zero());M[i],M[j]=M[j],M[i];d=M[i][i];M[i]=[a/d for a in M[i]]
  for j in range(n):
   if j!=i:c=M[j][i];M[j]=[a-c*b for a,b in zip(M[j],M[i])]
 return [r[-1] for r in M]
def branches(p,K,Q,P,state,n):
 for f,m in P.factor()[1]:
  d=f.degree();assert m>=1
  if d==1:yield K,Q,-f[0]/f[1],state,n;continue
  K1=fq_default_ctx(p,int(K.degree())*d,var='z');Q1=fq_default_poly_ctx(K1);zb=Q1(list(map(int,K.modulus().coeffs()))).roots();assert len(zb)==K.degree();q=zb[-1][0];cv=lambda z:hor(list(map(int,z.to_list())),q);roots=Q1([cv(c) for c in f.coeffs()]).roots();assert len(roots)==d;yield K1,Q1,roots[0][0],list(map(cv,state)),n*d
def run(p,v,star,rear):
 l=[1,-20,90,-140,70];a=(2+2*v)%p;b=(2-2*v if star else 3+4*v)%p;m=(0 if star else (1+6*v)*pow(2,-1,p))%p;ah=(a-1)*pow(2,-1,p)%p;bh=(b-1-m)*pow(2,-1,p)%p;C=nmod_mpoly_ctx.get(('g','u'),p);gg,uu=C.gens();ku=1+2*uu-uu*uu;Lx=hor(l,gg);lc=hor(l,gg*(1+uu));ld=hor(l,gg*(3-uu if rear else 1+2*uu));f0=lc-ku*Lx;f1=ld-ku*Lx if rear else (-2+uu+4*uu*uu-uu**3)*ld+ku*(2+3*uu-12*uu*uu+4*uu**3)*Lx;Ap,rr=divmod(f0,uu);Bp,rs=divmod(f1,2-uu if rear else uu);assert not rr and not rs;N=Ap.resultant(Bp,0);nd=N.to_dict();P=nmod_poly([int(nd.get((0,i),0)) for i in range(N.degrees()[1]+1)],p);res=Counter()
 for ft,n0 in P.factor()[1]:
  n=ft.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));U=fq_default_poly_ctx(F);u0=F.gen() if n>1 else F(-int(ft[0]));k=1+2*u0-u0**2
  if u0.is_zero() or k.is_zero() or (rear and (u0==1 or u0==2)):continue
  def matrix(F0):
   cs={}
   for (i,j),z in F0.to_dict().items():cs[i]=cs.get(i,F(0))+int(z)*u0**int(j)
   return U([cs.get(j,F(0)) for j in range(1+max(cs))])
  gi=matrix(Ap).gcd(matrix(Bp));assert not gi.is_zero()
  for f,qu,g,uvv,n1 in branches(p,F,U,gi,[u0],n):
   u1=uvv[0]
   if g.is_zero():continue
   A,B,m1,ha,hb=map(f,(a,b,m,ah,bh));lA,lB,lg=hor(l,g*A),hor(l,g*B),hor(l,g);assert not (lA*lB*lg).is_zero();sf=(hb/lB-ha/lA)/(B-A);coef=ha/lA-A*sf;assert not sf.is_zero();ZT=qu.gen();H=-(ZT**3/3-ZT**2-(A+B)*(ZT**2/2-ZT)+A*B*(ZT-1))/(-4*f(1)/3+2*(A+B)-2*A*B);S4,rem=divmod((coef+sf*ZT)*hor(l,g*ZT)-H,(ZT-A)*(ZT-B));assert S4.degree()==3 and rem.is_zero()
   for K,Q,s,aux,n2 in branches(p,f,qu,S4,[g,u1,A,B,m1,ha,hb,coef,sf],n1):
    gg,u,A0,B0,m1,hh,ii,cd,beta=aux;xx=1-gg;Z=Q.gen();zero=K(0);one=K(1);L=Q(l)/70;W=Q([sum(L[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);dw,invW,_=W.xgcd(L);assert dw==1;h=lambda z:hor(l,gg*z)*(cd+beta*z)
    c=xx-gg*u;d=xx-gg*(2-u if rear else 2*u);sites=[gg*A0,gg*B0,gg*s,xx,c,d];k=1+2*u-u*u;V=(-invW)%L
    assert all(sites[i]!=sites[j] for i in range(6) for j in range(i)) and all(not L(k).is_zero() for k in sites)
    rows=[[L(y)*y**j for j in range(5)]+[V(y),-y**5*L(y)] for y in sites];
    sol=solve(rows)
    D9=L*Q(sol[:5]+[one])+sol[5]*V;G6=prod([Z-y for y in sites],start=Q([1]));Q3,rem=divmod(D9,G6);assert rem.is_zero() and Q3.degree()==3;U3=hor(Q3.coeffs(),gg*Z)
    th=A0**3-A0**4/4+2*hh;ti=B0**3-B0**4/4+2*ii+m1*A0**3;Jh=hh;Ji=ii+m1*hh;hs=h(s)
    def reads(y,H,sites,hs0):
     n=len(sites);M=[y-1-2*H,y*y/2-y-2*H,y**3/3-y*y-4*H/3];tt=solve([[w**j for w in sites]+[M[j]] for j in range(n)]);va=y**3-y**4/4+2*H+sum((w**3*t for w,t in zip(sites,tt)),zero);vb=H+sum((w*t for w,t in zip(hs0,tt)),zero);return va,vb
    def resids(y,H,tu,au):
     def ex(r,rA,rB):return hh*ii*(B0-A0)*r-H*(rA*ii*(B0-y)+rB*hh*(y-A0))
     return ex(tu,th,ti),ex(au,Jh,Ji)
    va,vb=resids(s,hs,*reads(s,hs,[A0,B0],[hh,ii]));xx0=[A0,B0,s];hh0=[hh,ii,hs]
    def literal(y):
     hy=h(y);ta,aa=resids(y,hy,*reads(y,hy,xx0,hh0));return va*aa-vb*ta
    pts=list(map(K,range(-8,-1)));P5=sum((literal(z)*prod([(Z-w)/(z-w) for w in pts if w!=z],start=Q([1])) for z in pts),Q([]));assert all(P5(K(i))==literal(K(i)) for i in (39,97));assert (U3.degree(),P5.degree(),U3.gcd(P5).degree())==(3,6,0);res[U3.degree(),P5.degree(),U3.gcd(P5).degree()]+=n2
 assert sum(res.values())==(30 if rear else 69);print('literal rear-gap-first projection, six-peg D9 and physical fifth three-tap rank',p,v,star,rear,P.degree(),sorted(res.items()),flush=True)
if __name__=='__main__':
 for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
  for v in vs:
   for a,b in product((True,False),repeat=2):run(p,v,a,b)
