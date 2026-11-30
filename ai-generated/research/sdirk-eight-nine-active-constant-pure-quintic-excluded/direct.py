"""Independent quintic head/rear laws and overdetermined degree-nine scalar interpolation at six physical pegs."""
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from math import lcm,prod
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
def run(p,v,star,rear):
 l=[-1,30,-210,560,-630,252];a=(2+2*v)%p;b=(2-2*v if star else 3+4*v)%p;m=(0 if star else (1+6*v)*pow(2,-1,p))%p;ah=(a-1)*pow(2,-1,p)%p;bh=(b-1-m)*pow(2,-1,p)%p;P=nmod_poly([0,1],p);G=bh*hor(l,a*P)-ah*hor(l,b*P);res=Counter();assert G.degree()>=4
 for f,n0 in G.factor()[1]:
  deg=f.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));U=fq_default_poly_ctx(F);g=F.gen() if deg>1 else F(-int(f[0]));Z=U.gen();x=1-g;A,B,m0,ha,hb=map(F,(a,b,m,ah,bh));q=hor(l,A*g)/ha
  # The fourth's input coefficient solves 3 actual scalar moment equations at named predecessor clocks.
  H=-(Z**3/3-Z**2-(A+B)*(Z**2/2-Z)+A*B*(Z-1))/(-4*F(1)/3+2*(A+B)-2*A*B);S4,r=divmod(hor(l,g*Z)-q*H,(Z-A)*(Z-B));assert r.is_zero() and S4.degree()==3
  c=x-g*Z;d=x-g*(2-Z if rear else 2*Z);ku=1+2*Z-Z**2
  if rear:T=(2-Z)*hor(l,c)-Z*hor(l,d)+(2*Z-2)*ku*hor(l,x)
  else:
   h=-2+Z+4*Z**2-Z**3;j=2+3*Z-12*Z**2+4*Z**3;T=h*hor(l,d)+2*j*hor(l,c)-ku*j*hor(l,x)
  prev=[U([g*A]),U([g*B]),U([x]),c,d];bad=Z*ku
  for i,z in enumerate(prev):
   for t in prev[:i]:bad*=z-t
  while (cc:=T.gcd(bad)).degree()>0:T=T//cc
  print("degrees",star,rear,deg,G.degree(),T.degree(),flush=True)
  for (ss,ms),(uu,mu) in product(S4.factor()[1],T.factor()[1]):
   assert ms==mu==n0==1;sd,ud=ss.degree(),uu.degree();fd=deg*lcm(sd,ud)
   if fd==deg:K=F;Q=U;cv=lambda z:z
   else:
    K=fq_default_ctx(p,fd,var='z');Q=fq_default_poly_ctx(K);roots=Q(list(map(int,f.coeffs()))).roots();assert len(roots)==deg;g1=roots[-1][0];cv=lambda z:hor(list(map(int,z.to_list())),g1)
   kr=lambda z:Q([cv(c) for c in z.coeffs()]);ssr,uur=kr(ss).roots(),kr(uu).roots();assert len(ssr)==sd and len(uur)==ud;gg,A0,B0,m1,hh,ii,cd,xx=map(cv,(g,A,B,m0,ha,hb,q,x));Z=Q.gen();zero=K(0);one=K(1);L=Q(l)/252;W=Q([sum(L[j]/(j-i) for j in range(i+1,6)) for i in range(5)]);dw,invW,_=W.xgcd(L);assert dw==1;h=lambda z:hor(l,gg*z)/cd
   for (s,_),(u,_) in product(ssr,uur):
    c=xx-gg*u;d=xx-gg*(2-u if rear else 2*u);sites=[gg*A0,gg*B0,gg*s,xx,c,d];k=1+2*u-u*u;rho=(Z-c)*k*hor(l,xx)+(xx-Z)*hor(l,c);V=(-rho*invW)%L
    # D9 = monic L times a monic quintic plus an unknown scalar multiple of V
    rows=[[L(y)*y**j for j in range(4)]+[V(y),-y**4*L(y)] for y in sites];sol=None
    for ix in __import__('itertools').combinations(range(6),5):
     try:sol=solve([rows[j] for j in ix]);break
     except StopIteration:pass
    assert sol is not None;chk=[sum((a*b for a,b in zip(sol,r)),zero)-r[-1] for r in rows];ng=sum(L(y).is_zero() for y in sites);assert not all(x.is_zero() for x in chk);res['inconsistent six physical pegs',ng]+=deg
 print('direct six-peg degree-nine coefficient solve at physical sites vs full consistency',p,v,star,rear,sorted(res.items()),flush=True)
if __name__=='__main__':
 for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
  for v in vs:
   for a,b in product((True,False),repeat=2):run(p,v,a,b)
