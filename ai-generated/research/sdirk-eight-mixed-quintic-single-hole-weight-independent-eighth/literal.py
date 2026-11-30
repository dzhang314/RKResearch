"""Numerical interpolation in F_p of directly calibrated shape, signed five-peg residues and fifth taps."""
from flint import nmod_poly
from itertools import combinations
from hashlib import sha256

def make(p,v,u,g,s,fr):
 zz=lambda a:nmod_poly(a,p);X=zz([0,1]);iv=lambda a:pow(int(a)%p,-1,p);a=(2+2*v)%p;b=(2-2*v if fr.startswith('star') else 3+4*v)%p;lam=0 if fr.startswith('star') else (1+6*v)*iv(2)%p;ha=(a-1)*iv(2)%p;hb=(b-1-lam)*iv(2)%p;ell=zz([iv(70),-2*iv(7),9*iv(7),-2,1]);cub=zz([-iv(20),3*iv(5),-3*iv(2),1]);H4=zz([a*b,-a-b-a*b,1+(a+b)*iv(2),-iv(3)])*iv(-4*iv(3)+2*(a+b)-2*a*b);hs=int(H4(s));E2=(X-a)*(X-b);e2=int(E2(s));g%=p;s%=p;x=(1-g)%p;c=(x-g*u)%p;ga=g*a%p;gb=g*b%p;q=g*s%p;kk=(1+2*u-u*u)%p;sites=(ga,gb,q,c,x)
 if not g or not e2 or not hs or len(set(sites))!=5:return
 LP=lambda aa,bb:((b-X)*aa+(X-a)*bb)*iv(b-a);ellY=zz([int(k)*pow(g,j,p) for j,k in enumerate(ell.coeffs())]);ll=LP(int(ell(ga))*iv(ha),int(ell(gb))*iv(hb));DP,rr=divmod(ellY-ll*H4,E2);assert rr.is_zero();D=int(DP(s));r0=(b-a)*D%p
 if not r0:return
 VA=LP(1,(hb+lam*ha)*iv(hb));VT=LP((a**3+a-1-a**4*iv(4))*iv(ha),(b**3+b-1-lam+lam*a**3-b**4*iv(4))*iv(hb));pq=lambda x,h:((x-1-2*h)%p,(x*x*iv(2)-x-2*h)%p,(x**3*iv(3)-x*x-4*h*iv(3))%p)
 m0,m1,m2=pq(s,hs);w=(b*m0-m1)*iv(b-a)%p;z=(m0-w)%p;RA=(hs+w*ha+z*hb-int(VA(s))*hs)*iv(e2)%p;RT=(2*hs+s**3-s**4*iv(4)+w*a**3+z*b**3-int(VT(s))*hs)*iv(e2)%p
 def fit(z):return (gb-X)*int(z(ga))*iv(ha)+(X-ga)*int(z(gb))*iv(hb)
 l0=fit(ell);rs=[]
 for i,xi in enumerate(sites):
  ww=pow(-1,4-i);lst=[j for j in sites if j!=xi]
  for a0,b0 in combinations(lst,2):ww=ww*(b0-a0)%p
  rs.append(ww*int(ell(xi))%p)
 if fr=='starCubic':
  if not DP[2]:return
  yf=(-s-int(DP[1])*iv(DP[2]))%p
 elif fr=='starNoncubic':yf=(3*s-1)*iv(2)%p
 else:yf=None
 if yf is not None and yf in (a,b,s):return
 eq=lambda y0:(y0-a)*(y0-b)*(y0-s)%p
 def observe(y0):
  def trial(h):
   m0,m1,m2=pq(y0,h);w=[(m2-(j+k)*m1+j*k*m0)*iv((i-j)*(i-k))%p for i,j,k in ((a,b,s),(b,s,a),(s,a,b))];ra=h+sum(v*hh for v,hh in zip(w,(ha,hb,hs)))-int(VA(y0))*h;rt=2*h+y0**3-y0**4*iv(4)+sum(v*hh**3 for v,hh in zip(w,(a,b,s)))-int(VT(y0))*h;L=int(ellY(y0))-int(ll(y0))*h;return ((D*ra-RA*L)%p,(D*rt-RT*L)%p)
  z=trial(0);hi=trial(1);e=tuple((h-w)%p for h,w in zip(hi,z));q5=(z[0]*e[1]-z[1]*e[0])*iv(eq(y0)*D)%p;return e,z,q5
 def shape(R0):
  z=g*R0%p;q3,r=divmod(int(ell(z))*cub-int(cub(z))*ell,X-z);assert r.is_zero();l=fit(q3);r1=((gb-ga)*int(q3(q))-hs*int(l(q)))*iv(g*e2)%p;U=q3*r0-ell*r1;V=l*r0-l0*r1;iU=lambda x:int(U(x));iV=lambda x:int(V(x));su=iU(x);tv=iV(x);T=(2*iU(c)*tv-kk*su*iV(c))*iv(g)%p;sm=0
  for i,xi in enumerate(sites):
   sc=((gb-ga)*kk*hs*su*iv(ha) if i==0 else (gb-ga)*kk*hs*su*iv(hb) if i==1 else (gb-ga)*kk*su if i==2 else 2*hs*tv if i==3 else kk*hs*tv)
   sm=(sm+rs[i]*(xi-z)*iV(xi)*sc)%p
  N=sm*iv(pow(g,5,p)*e2*(x-ga)*(x-gb)*(x-q))%p;return U,V,T,N
 return yf,eq,observe,shape,DP,H4,r0,a,b

def interp(xs,ys,p):
 X=nmod_poly([0,1],p);v=X*0;d=v+1
 for x,y in zip(xs,ys):v+=d*((y-int(v(x)))*pow(int(d(x)),-1,p)%p);d*=X-x
 return v

def sgr(A,B,n,m,p):
 a,b=A.degree(),B.degree()
 if a<0 or b<0 or (a<n and b<m):return 0
 h=int(A.resultant(B));return h*pow(-int(B[b]) if m%2 else int(B[b]),n-a,p)*pow(int(A[a]),m-b,p)%p

def vals(p,v,u,g,s,fr):
 z=make(p,v,u,g,s,fr)
 if z is None:return
 yf,eq,obs,makeR,D,H4,r0,a,b=z;disc=[makeR(i) for i in range(9)];R=list(range(9));Ts,Ns=map(list,zip(*[(t,n) for _,_,t,n in disc]));T,N=interp(R[:7],Ts[:7],p),interp(R[:8],Ns[:8],p);assert all((int(T(r)),int(N(r)))==(t,n) for r,t,n in zip(R,Ts,Ns));iv=lambda a:pow(int(a)%p,-1,p)
 def single(y):
  lens=[];e,z,q=obs(y);h=H4(y);gy=g*y%p
  for i in range(2):
   ys=[]
   for U,V,_,_ in disc:
    if fr=='starCubic':i0=(g*(b-a)*int(U(gy))-int(h)*int(V(gy)))*int(D[2])*iv(g*g*eq(y)*int(D(s)))%p
    else:i0=(g*(b-a)*e[i]*int(U(gy))+z[i]*int(V(gy)))*iv(g*g*eq(y)*r0)%p
    ys.append(i0)
   f=interp(R[:4],ys[:4],p);assert all(int(f(r))==x for r,x in zip(R,ys));lens.append(f)
  return q,sgr(lens[0],T,3,6,p),sgr(lens[1] if fr=='arithmetic' else lens[0],N,3,7,p)
 if fr!='arithmetic':return single(yf)[1:]
 yy=[i for i in range(22) if i not in (a,b,s)][:16];ds=[single(y) for y in yy];qe,be,ze=[interp(yy[:n+1],[x[i] for x in ds[:n+1]],p) for i,n in enumerate((2,12,14))];assert all(tuple(int(z(y)) for z in (qe,be,ze))==row for y,row in zip(yy,ds));return sgr(qe,be,2,12,p),sgr(qe,ze,2,14,p)
