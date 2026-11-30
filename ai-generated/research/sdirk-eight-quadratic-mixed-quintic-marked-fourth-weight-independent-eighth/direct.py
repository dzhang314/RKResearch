"""Independent scalar heights, actual trial fifth taps and a barycentric test of the true marked-quartic quotient."""
from pathlib import Path
from flint import fmpz_mod_poly_ctx as MS,fq_default_ctx as FF,fq_default_poly_ctx as PP
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-zero-l3-silent8-closed'))
from residue_tools import extend
def prod(z,xs):
 for a in xs:z*=a
 return z
def interp(X,points):
 f=X*0;o=f+1
 for z,y in points:f+=o*((y-f(z))/o(z));o*=X-z
 return f
def syl(f,g,m,n,K):
 def co(p,j):return p[j] if 0<=j<=p.degree() else K(0)
 a=[[co(f,m+i-j) for j in range(n+m)] for i in range(n)]+[[co(g,n+i-j) for j in range(n+m)] for i in range(m)];d=K(1)
 for i in range(n+m):
  j0=next((j for j in range(i,n+m) if not a[j][i].is_zero()),None)
  if j0 is None:return K(0)
  if j0!=i:a[i],a[j0]=a[j0],a[i];d=-d
  d*=a[i][i]
  for j in range(i+1,n+m):
   v=a[j][i]/a[i][i]
   if not v.is_zero():
    for k in range(i+1,n+m):a[j][k]-=v*a[i][k]
 return d
def trial(K,P,fr,s,t,v,u):
 x=P.gen();A=K(2+v);B=K(2-v if fr=='star' else 3+2*v);m=K(0) if fr=='star' else K(1+3*v)/2;ha=(A-1)/2;hb=(B-1-m)/2;T=t+1;k=1+2*u-u*u;c=t-u
 C=x**3-3*T*x*x/2+3*T*T*x/5-T**3/20;L=x**4-2*T*x**3+9*T*T*x*x/7-2*T**3*x/7+T**4/70;ds=L(s)
 if ds.is_zero():return
 q,rr=divmod(ds*C-C(s)*L,x-s);assert rr.is_zero()
 def line(a,b):return ((B-x)*a+(x-A)*b)/(B-A)
 ll=line(L(A)/ha,L(B)/hb);lq=line(q(A)/ha,q(B)/hb);E=lambda z:(z-A)*(z-B)
 va0=line(K(1),(hb+m*ha)/hb);vt0=line((A**3+A-1-A**4/4)/ha,(B**3+B-1-m+m*A**3-B**4/4)/hb)
 m0=s-1;m1=s*s/2-s;a=(B*m0-m1)/(B-A);b=m0-a;ra=a*ha+b*hb;rt=s**3-s**4/4+a*A**3+b*B**3
 def read(y,h):
  m0=y-1-2*h;m1=y*y/2-y-2*h;m2=y**3/3-y*y-4*h/3
  w=[(m2-(j+k)*m1+j*k*m0)/((i-j)*(i-k)) for i,j,k in ((A,B,s),(B,s,A),(s,A,B))]
  p=(h+w[0]*ha+w[1]*hb-va0(y)*h,2*h+y**3-y**4/4+w[0]*A**3+w[1]*B**3+w[2]*s**3-vt0(y)*h)
  return [(ds*d0-r*(L(y)-ll(y)*h))/E(s) for d0,r in zip(p,(ra,rt))]
 def vals(y):
  z=read(y,K(0));hi=read(y,K(1));e=[a-b for a,b in zip(hi,z)];qs=(z[0]*e[1]-z[1]*e[0])*E(s)/(E(y)*(y-s)*ds);profile=[];sizes=[]
  for r,b in zip(z,e):
   aa=(r*lq(y)+b*q(y))/E(y);bb=-(r*ll(y)+b*L(y))/E(y);profile.append((aa,bb));sv=lambda i:aa*L(i)+bb*q(i);tv=lambda i:aa*ll(i)+bb*lq(i)
   sizes.append(2*sv(c)*tv(t)-k*sv(t)*tv(c))
  return qs,*sizes,profile
 grid=[]
 for j in range(16):
  y=K(j)
  if E(y).is_zero() or (y-s).is_zero():continue
  grid.append((y,vals(y)))
  if len(grid)==8:break
 ps=[interp(x,[(z,t[l]) for z,t in grid[:n]]) for l,n in enumerate((3,7,7))]
 assert all(p(grid[-1][0])==grid[-1][1][i] for i,p in enumerate(ps))
 return ps,(vals,L,q,ll,lq,A,B,c,t,s)
def direct(fr,p,v,u):
 R=MS(p);a=2+v;b=2-v if fr=='star' else 3+2*v;H=R([a*b,-a-b-a*b,1+(a+b)*pow(2,-1,p),-pow(3,-1,p)]).monic();cnt=0
 for sf,e in H.factor()[1]:
  K=FF(modulus=sf);P=PP(K);s=K(-int(sf[0])) if sf.degree()==1 else K.gen();x=P.gen();grid=[]
  for i in range(142):
   t=K(i);o=trial(K,P,fr,s,t,v,u)
   if o is None:continue
   (q,ga,gt),_=o;grid.append((t,[syl(q,w,2,6,K) for w in (ga,gt)]))
   if len(grid)==82:break
  assert len(grid)==82;gg=[interp(x,[(t,o[j]) for t,o in grid[:-1]]) for j in range(2)];assert all(z.degree()==80 and z(grid[-1][0])==grid[-1][1][j] for j,z in enumerate(gg));h=gg[0].gcd(gg[1]);assert h.degree()==64 and h.gcd(h.derivative()).degree()==0
  for f,e in h.factor()[1]:
   F,W,ip,t=extend(K,P,f);S=ip(s);raw=trial(F,W,fr,S,t,v,u);assert raw is not None;(Q,ga,gt),(observe,L,q,ll,lq,A,B,c,t,S)=raw;h5=Q.gcd(ga).gcd(gt);assert Q.degree()==2 and h5.degree()==1;Y=-h5[0];*_,sh=observe(Y);aa,bb=next(x for x in sh if not(x[0].is_zero() and x[1].is_zero()));rs=aa*L+bb*q;rt=aa*ll+bb*lq;pegs=(A,B,c,t,Y)
   # Fourth divided difference of the cubic ordinates, cleared without dividing any prospective S-value.
   det=sum(((j-S)*rt(j)**2*L(j)*prod(F(1),[rs(k) for k in pegs if k!=j])/prod(F(1),[j-k for k in pegs if k!=j]) for j in pegs),F(0))
   assert all(j!=k for j,k in itertools.combinations(pegs,2)) and not det.is_zero();cnt+=f.degree()*sf.degree()
 assert cnt==192;print('direct 82-height reconstruction of both degree-80 parents and actual 5-peg cofactor, all 192 terminal/fifth embeddings',fr,p,v,u,cnt,flush=True)
if __name__=='__main__':
 for fr in ('star','arithmetic'):
  for v in (362,-362):direct(fr,65521,v,34073)
