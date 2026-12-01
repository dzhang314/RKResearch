"""Independent direct head and rear laws, degree-nine scalar interpolation at six physical pegs, and literal fifth taps."""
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
 l=[1,-20,90,-140,70];a=(2+2*v)%p;b=(2-2*v if star else 3+4*v)%p;m=(0 if star else (1+6*v)*pow(2,-1,p))%p;ah=(a-1)*pow(2,-1,p)%p;bh=(b-1-m)*pow(2,-1,p)%p;P=nmod_poly([0,1],p);G=bh*hor(l,a*P)-ah*hor(l,b*P);res=Counter();assert G.degree()==4
 for f,n0 in G.factor()[1]:
  deg=f.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));U=fq_default_poly_ctx(F);g=F.gen() if deg>1 else F(-int(f[0]));Z=U.gen();x=1-g;A,B,m0,ha,hb=map(F,(a,b,m,ah,bh));q=hor(l,A*g)/ha
  # The fourth's input coefficient solves 3 actual scalar moment equations at named predecessor clocks.
  H=-(Z**3/3-Z**2-(A+B)*(Z**2/2-Z)+A*B*(Z-1))/(-4*F(1)/3+2*(A+B)-2*A*B);S4,r=divmod(hor(l,g*Z)-q*H,(Z-A)*(Z-B));assert r.is_zero() and S4.degree()==2
  c=x-g*Z;d=x-g*(2-Z if rear else 2*Z);ku=1+2*Z-Z**2
  if rear:T=(2-Z)*hor(l,c)-Z*hor(l,d)+(2*Z-2)*ku*hor(l,x)
  else:
   h=-2+Z+4*Z**2-Z**3;j=2+3*Z-12*Z**2+4*Z**3;T=h*hor(l,d)+2*j*hor(l,c)-ku*j*hor(l,x)
  prev=[U([g*A]),U([g*B]),U([x]),c,d];bad=Z*ku
  for i,z in enumerate(prev):
   for t in prev[:i]:bad*=z-t
  while (cc:=T.gcd(bad)).degree()>0:T=T//cc
  assert T.degree()=={(True,True):0,(True,False):5,(False,True):2,(False,False):4}[star,rear]
  for (ss,ms),(uu,mu) in product(S4.factor()[1],T.factor()[1]):
   assert ms==mu==n0==1;sd,ud=ss.degree(),uu.degree();fd=deg*lcm(sd,ud)
   if fd==deg:K=F;Q=U;cv=lambda z:z
   else:
    K=fq_default_ctx(p,fd,var='z');Q=fq_default_poly_ctx(K);roots=Q(list(map(int,f.coeffs()))).roots();assert len(roots)==deg;g1=roots[-1][0];cv=lambda z:hor(list(map(int,z.to_list())),g1)
   kr=lambda z:Q([cv(c) for c in z.coeffs()]);ssr,uur=kr(ss).roots(),kr(uu).roots();assert len(ssr)==sd and len(uur)==ud;gg,A0,B0,m1,hh,ii,cd,xx=map(cv,(g,A,B,m0,ha,hb,q,x));Z=Q.gen();zero=K(0);one=K(1);L=Q(l)/70;W=Q([sum(L[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);dw,invW,_=W.xgcd(L);assert dw==1;h=lambda z:hor(l,gg*z)/cd
   for (s,_),(u,_) in product(ssr,uur):
    c=xx-gg*u;d=xx-gg*(2-u if rear else 2*u);sites=[gg*A0,gg*B0,gg*s,xx,c,d];k=1+2*u-u*u;rho=(Z-c)*k*hor(l,xx)+(xx-Z)*hor(l,c);V=(-rho*invW)%L
    # Six known physical equations for the seven coefficients of the full nodal family.
    # V0,V1 interpolate -rho and -X*rho divided by W in the Gauss quotient.
    V1=(V*Z)%L;rows=[[L(y)*y**j for j in range(5)]+[V(y),V1(y)] for y in sites];rhs=[-y**5*L(y) for y in sites]
    for free in range(7):
     rr=[row[:free]+row[free+1:] for row in rows]
     try:cp=solve([q0+[b] for q0,b in zip(rr,rhs)]);ck=solve([q0+[-row[free]] for q0,row in zip(rr,rows)])
     except StopIteration:continue
     break
    else:raise AssertionError('six physical rows lost rank')
    cp.insert(free,zero);ck.insert(free,one);D0=L*Q(cp[:5]+[one])+cp[5]*V+cp[6]*V1;D1=L*Q(ck[:5])+ck[5]*V+ck[6]*V1;G6=prod([Z-y for y in sites],start=Q([1]));Q0,r0=divmod(D0,G6);Q1,r1=divmod(D1,G6);assert r0.is_zero() and r1.is_zero() and Q0.degree()==3 and Q1.degree()<=2 and not Q1.is_zero()
    t=gg*Z
    def dd(pol,i):return sum((pol[j]*t**(j-1-i) for j in range(i+1,pol.degree()+1)),Q([]))
    hs2=[hor(Q1.coeffs(),t)*dd(Q0,i)-hor(Q0.coeffs(),t)*dd(Q1,i) for i in range(3)]
    # Re-solve the three physical donor values rather than inserting mask coefficients.
    hh3=-2+u+4*u*u-u**3;jj3=2+3*u-12*u*u+4*u**3;rn=[one,k,k if rear else -k*jj3/hh3];rr0=[one,1+u,3-u if rear else 1+2*u];a0,a1,a2=solve([[one,q0,q0*q0,r0] for q0,r0 in zip(rr0,rn)])
    Y=(1-Z)/gg;ww=(3-a2*(1+k))*(Y-1)-k*(3*a1/2+2*a2);bb0=3*a0*(Y-1)+a1*(3*Y*Y/2-3*Y)+a2*(Y**3-3*Y**2)
    M,rm=divmod((xx-c)*ww*hor(l,Z)-bb0*rho,(Z-xx)*(Z-c)*(Z-d));assert rm.is_zero() and M.degree()==2
    h0,h1,h2=hs2;a0,a1,a2=(M[j] for j in range(3));T7=(h2*a0-h0*a2)**2-(h2*a1-h1*a2)*(h1*a0-h0*a1)
    th=A0**3-A0**4/4+2*hh;ti=B0**3-B0**4/4+2*ii+m1*A0**3;Jh=hh;Ji=ii+m1*hh;hs=h(s)
    def reads(y,H,sites,hs0):
     n=len(sites);M=[y-1-2*H,y*y/2-y-2*H,y**3/3-y*y-4*H/3];tt=solve([[w**j for w in sites]+[M[j]] for j in range(n)]);va=y**3-y**4/4+2*H+sum((w**3*t for w,t in zip(sites,tt)),zero);vb=H+sum((w*t for w,t in zip(hs0,tt)),zero);return va,vb
    def resids(y,H,tu,au):
     def ex(r,rA,rB):return hh*ii*(B0-A0)*r-H*(rA*ii*(B0-y)+rB*hh*(y-A0))
     return ex(tu,th,ti),ex(au,Jh,Ji)
    va,vb=resids(s,hs,*reads(s,hs,[A0,B0],[hh,ii]));xx0=[A0,B0,s];hh0=[hh,ii,hs]
    def literal(y):
     hy=h(y);ta,aa=resids(y,hy,*reads(y,hy,xx0,hh0));return va*aa-vb*ta
    pts=list(map(K,range(-7,-1)));P5=sum((literal(z)*prod([(Z-w)/(z-w) for w in pts if w!=z],start=Q([1])) for z in pts),Q([]));assert all(P5(K(i))==literal(K(i)) for i in (39,97));assert P5.degree()==5;P2,rm=divmod(P5,(Z-A0)*(Z-B0)*(Z-s));assert rm.is_zero() and P2.degree()==2 and T7.degree()==4 and P2.gcd(T7)==1;res[Q0.degree(),Q1.degree(),P2.degree(),T7.degree()]+=deg
 print('direct one-parameter degree-nine nodal family and fifth/seventh Bezoutian test',p,v,star,rear,sorted(res.items()),flush=True)
if __name__=='__main__':
 for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
  for v in vs:
   for a,b in product((True,False),repeat=2):run(p,v,a,b)
