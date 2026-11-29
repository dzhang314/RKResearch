"""Independent direct physical fifth/ordinary quadrature samples at p=1201.
No symbolic head polynomials or projected input are imported."""
from hashlib import sha256
from functools import lru_cache
from flint import nmod_poly
p=1201;t=168;u=566;g=1;inv=lambda c:pow(int(c)%p,-1,p)
def pol(v):return nmod_poly([int(c)%p for c in v],p)
X=pol([0,1]);L4=pol([inv(70),-2*inv(7),9*inv(7),-2,1]);L3=pol([-inv(20),3*inv(5),-3*inv(2),1]);k=(1+2*u-u*u)%p
def moment(f,j=0):return sum(int(c)*inv(i+j+1) for i,c in enumerate(f.coeffs()))%p
def line(a,b,x,y):return (x*(b-X)+y*(X-a))*inv(b-a)
def fit(a,b,ha,hb,P):return (b-X)*int(P(a))*inv(ha)+(X-a)*int(P(b))*inv(hb)
def pm(Y,h):return ((Y-1-2*h)%p,(Y*Y*inv(2)-Y-2*h)%p,(Y**3*inv(3)-Y*Y-4*h*inv(3))%p)
@lru_cache(None)
def basis(xs):
 out=[]
 for i,x in enumerate(xs):
  v=pol([1])
  for j,z in enumerate(xs):
   if i!=j:v*=X-z
  out.append(v*inv(v(x)))
 return out
def interpolate(xs,ys):return sum((v*y for v,y in zip(basis(xs),ys)),pol([]))
def syl(a,b,n,m):
 # Fixed sizes, also in a fiber where one or both leading coefficients drop.
 d,e=a.degree(),b.degree()
 if d<0 or e<0 or (d<n and e<m):return 0
 val=int(a.resultant(b))
 if d<n:val=val*pow((-1)**m*int(b[e]),n-d,p)%p
 if e<m:val=val*pow(int(a[d]),m-e,p)%p
 return val
def build(front):
 A=(2+2*t)%p;B=((2-2*t) if front=='star' else (3+4*t))%p;m=0 if front=='star' else (1+6*t)*inv(2)%p
 ha=(A-1)*inv(2)%p;hb=(B-1-m)*inv(2)%p
 a,b=g*A%p,g*B%p;x=(1-g)%p;c=(x-g*u)%p
 hp=pol([v*inv(-4*inv(3)+2*(A+B)-2*A*B) for v in (A*B,-A-B-A*B,1+(A+B)*inv(2),-inv(3))])
 l=lambda Y:int(L4(g*Y%p))
 LH=line(A,B,l(A)*inv(ha)%p,l(B)*inv(hb)%p)
 LA=line(A,B,1,(hb+m*ha)*inv(hb)%p)
 LT=line(A,B,(A**3+A-1-A**4*inv(4))*inv(ha)%p,(B**3+B-1-m+m*A**3-B**4*inv(4))*inv(hb)%p)
 rvals=tuple(range(12));sv=[]
 # Only direct valid literal evaluations in the sampling grid. Collisions
 # remain included in the recovered polynomial coefficients and resultants.
 def sdata(s):
  h=int(hp(s));es=(s-A)*(s-B)%p
  D=(l(s)-int(LH(s))*h)*inv(es)%p
  q=g*s%p;K0=fit(a,b,ha,hb,L4);r0=((b-a)*int(L4(q))-h*int(K0(q)))*inv(g*es)%p
  assert r0==(B-A)*D%p
  l0,l1,l2=pm(s,h);al=(B*l0-l1)*inv(B-A)%p;be=(l0-al)%p
  assert (al*A*A+be*B*B-l2)%p==0
  ra=(h+al*ha+be*hb-int(LA(s))*h)*inv(es)%p
  rt=(s**3-s**4*inv(4)+2*h+al*A**3+be*B**3-int(LT(s))*h)*inv(es)%p
  return h,D,q,K0,r0,ra,rt
 for s in range(p):
  if s in (A,B):continue
  h,D,q,K0,r0,ra,rt=sdata(s)
  if not r0:continue
  yf=(3*s-1)*inv(2)%p
  if front=='star' and yf in (s,A,B):continue
  sv.append(s)
  if len(sv)==(56 if front=='star' else 120):break
 out=[[],[]]
 for s in sv:
  h,D,q,K0,r0,ra,rt=sdata(s)
  shape=[]
  for r in rvals:
   z=g*r%p;phi,rem=divmod(int(L4(z))*L3-int(L3(z))*L4,X-z); assert not rem
   K1=fit(a,b,ha,hb,phi)
   r1=((b-a)*int(phi(q))-h*int(K1(q)))*inv(g*(s-A)*(s-B))%p
   U=r0*phi-r1*L4;V=r0*K1-r1*K0
   Iu=moment(U);assert (2800*Iu+r0)%p==0
   T=(2*int(U(c))*int(V(x))-k*int(U(x))*int(V(c)))*inv(g)%p
   shape.append((z,U,V,Iu,T))
  yt=(tuple((y for y in range(35) if y not in (A,B,s)))[:28] if front=='arithmetic' else (((3*s-1)*inv(2)%p),))
  ew=[[],[]];qv=[]
  for y in yt:
   e3=(y-A)*(y-B)*(y-s)%p;q5=g*y%p
   def calibration(tap):
    d0,d1,d2=pm(y,tap);hp=[]
    for A0,B0,C0 in ((A,B,s),(B,s,A),(s,A,B)):
     hp.append((d2-(B0+C0)*d1+B0*C0*d0)*inv((A0-B0)*(A0-C0))%p)
    z0=(tap+sum(v*h0 for v,h0 in zip(hp,(ha,hb,h)))-int(LA(y))*tap)%p
    z1=(y**3-y**4*inv(4)+2*tap+sum(v*w**3 for v,w in zip(hp,(A,B,s)))-int(LT(y))*tap)%p
    dc=l(y)-int(LH(y))*tap
    return ((D*z0-ra*dc)%p,(D*z1-rt*dc)%p)
   ca,ct=calibration(0);v0,v1=calibration(1);ea=(v0-ca)%p;et=(v1-ct)%p
   qv.append((ca*et-ct*ea)*inv(e3*D)%p)
   P4=pol([1])
   for w in (a,b,q,q5):P4*=X-w
   P6=P4*(X-c)*(X-x);m0,m1=moment(P6,1),moment(P6)
   fs,ft,ts,ns=[],[],[],[]
   for z,U,V,Iu,T in shape:
    if front=='star':
     scale=4*inv(g**2*(s-1)*(y-A)*(y-B)*r0)%p
    else:scale=inv(g**2*e3*r0)
    fs.append(((b-a)*ea*int(U(q5))+ca*int(V(q5)))*scale%p)
    ft.append(((b-a)*et*int(U(q5))+ct*int(V(q5)))*scale%p)
    mc=k*int(V(x))*int(P4(c))%p;mx=2*int(V(c))*int(P4(x))%p
    vj=int(U(z));pj=int(P6(z))
    n=((vj*m0-Iu*z*pj)*(mc+mx)-(vj*m1-Iu*pj)*(mc*c+mx*x))*inv(g*g)%p
    ts.append(T);ns.append(n)
   if front=='star':ft=fs
   pols=[]
   for d,vals in zip((3,3,6,10),(fs,ft,ts,ns)):
    f=interpolate(rvals[:d+1],vals[:d+1]);assert all(int(f(r))==a0 for r,a0 in zip(rvals,vals));pols.append(f)
   ew[0].append(syl(pols[0],pols[2],3,6));ew[1].append(syl(pols[1],pols[3],3,10))
  if front=='arithmetic':
   qpol=interpolate(yt[:3],qv[:3]);assert all(int(qpol(a0))==w for a0,w in zip(yt,qv))
   for j,d in enumerate((12,26)):
    f=interpolate(yt[:d+1],ew[j][:d+1]);assert all(int(f(a0))==w for a0,w in zip(yt,ew[j]))
    out[j].append(syl(qpol,f,2,d))
  else:
   for j in (0,1):out[j].append(ew[j][0])
 ds=(30,54) if front=='star' else (66,118);ans=[]
 for vals,d in zip(out,ds):
  f=interpolate(tuple(sv[:d+1]),vals[:d+1]);assert f.degree()==d and all(int(f(a0))==w for a0,w in zip(sv,vals));ans.append(f)
 B,N=ans;h,A,D=B.xgcd(N);assert h==1 and A*B+D*N==1
 dig=sha256((';'.join(','.join(str(int(c)) for c in f.coeffs()) for f in (B,N,A,D))).encode()).hexdigest()
 print(front,'direct fifth taps + signed monic law at p=1201,g=1; samples',len(sv),len(yt),len(rvals),'degrees',ds,'resultant',B.resultant(N),'digest',dig)
if __name__=='__main__':
 for f in ('star','arithmetic'):build(f)
