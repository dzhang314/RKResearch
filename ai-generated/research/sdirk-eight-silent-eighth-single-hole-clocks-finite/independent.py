"""Independent degree-dense vertical probes from physical predecessor moments.
At p=1201 only arithmetic and scalar finite quadrature utilities are reused."""
import importlib.util,sys
from pathlib import Path
from hashlib import sha256
from flint import nmod_mpoly_ctx,nmod_poly
sys.dont_write_bytecode=True
path=Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-single-hole-diagonal-finite'/'independent.py'
sp=importlib.util.spec_from_file_location('direct_fifth_scalar',path);z=importlib.util.module_from_spec(sp);sp.loader.exec_module(z)
p,t,u,X,L3,L4,k,inv,pol=z.p,z.t,z.u,z.X,z.L3,z.L4,z.k,z.inv,z.pol
pm,line,fit,I,ip=z.pm,z.line,z.fit,z.moment,z.interpolate
ctx=nmod_mpoly_ctx.get(('g','y','R'),p)
def clean(a):return int(a)%p
def cal(g,s,front):
 A=(2+2*t)%p;B=((2-2*t) if front=='star' else (3+4*t))%p;m=0 if front=='star' else (1+6*t)*inv(2)%p
 if s in (A,B):return
 ha=(A-1)*inv(2)%p;hb=(B-1-m)*inv(2)%p
 a,b=g*A%p,g*B%p;x=(1-g)%p;c=(x-g*u)%p;q=g*s%p
 hc=pol([f*inv(-4*inv(3)+2*(A+B)-2*A*B) for f in (A*B,-A-B-A*B,1+(A+B)*inv(2),-inv(3))])
 h=int(hc(s));es=(s-A)*(s-B)%p
 l=lambda Y:int(L4(g*Y%p))
 vals=[(l(A)*inv(ha),l(B)*inv(hb)),(1,(hb+m*ha)*inv(hb)),((A**3+A-1-A**4*inv(4))*inv(ha),(B**3+B-1-m+m*A**3-B**4*inv(4))*inv(hb))]
 LH,LA,LT=[line(A,B,clean(c),clean(d)) for c,d in vals]
 d0,d1,d2=pm(s,h);aa=(B*d0-d1)*inv(B-A)%p;bb=(d0-aa)%p;assert (aa*A*A+bb*B*B-d2)%p==0
 D=(l(s)-int(LH(s))*h)*inv(es)%p
 if not D:return
 ra=(h+aa*ha+bb*hb-int(LA(s))*h)*inv(es)%p
 rt=(s**3-s**4*inv(4)+2*h+aa*A**3+bb*B**3-int(LT(s))*h)*inv(es)%p
 K0=fit(a,b,ha,hb,L4);r0=((b-a)*int(L4(q))-h*int(K0(q)))*inv(g*es)%p
 assert r0==(B-A)*D%p
 def taps(y,h5):
  m0,m1,m2=pm(y,h5);v=[]
  for A0,B0,C0 in ((A,B,s),(B,s,A),(s,A,B)):
   v.append((m2-(B0+C0)*m1+B0*C0*m0)*inv((A0-B0)*(A0-C0))%p)
  v0=h5+sum(a0*b0 for a0,b0 in zip(v,(ha,hb,h)))-int(LA(y))*h5
  v1=y**3-y**4*inv(4)+2*h5+sum(a0*b0**3 for a0,b0 in zip(v,(A,B,s)))-int(LT(y))*h5
  L=l(y)-int(LH(y))*h5
  return (D*v0-ra*L)%p,(D*v1-rt*L)%p
 def fifth(y):
  e3=(y-A)*(y-B)*(y-s)%p
  ca,ct=taps(y,0);ea,et=taps(y,1);ea=(ea-ca)%p;et=(et-ct)%p
  return e3,ca,ct,ea,et,(ca*et-ct*ea)*inv(e3*D)%p
 def shape(R):
  r=g*R%p;phi,rem=divmod(int(L4(r))*L3-int(L3(r))*L4,X-r);assert not rem
  K1=fit(a,b,ha,hb,phi);r1=((b-a)*int(phi(q))-h*int(K1(q)))*inv(g*es)%p
  U=r0*phi-r1*L4;V=r0*K1-r1*K0
  assert (2800*I(U)+r0)%p==0
  return r,U,V
 def scalar(y,R):
  e3,ca,ct,ea,et,qf=fifth(y);r,U,V=shape(R);q5=g*y%p
  scale=(4*inv(g*g*(s-1)*(y-A)*(y-B)*r0) if front=='star' else inv(g*g*e3*r0))
  raw=lambda E,C:((b-a)*E*int(U(q5))+C*int(V(q5)))*scale%p
  ff=raw(ea,ca);ft=raw(et,ct) if front=='arithmetic' else ff
  P=pol([1])
  for x0 in (a,b,q,q5):P*=X-x0
  M=k*int(V(x))*int(P(c));W=2*int(V(c))*int(P(x));P=P*(X-x)*(X-c)
  Ur=int(U(r));Ip=I(U);Pr=int(P(r));L=Ur*I(P,1)-Ip*r*Pr;M0=Ur*I(P)-Ip*Pr
  n=(L*(M+W)-M0*(M*c+W*x))*inv(g*g)%p
  return ff,ft,(2*int(U(c))*int(V(x))-k*int(U(x))*int(V(c)))*inv(g)%p,n,qf
 return fifth,scalar

def grid(front):
 # Direct at s=0; three nested interpolations, each with unused test points.
 cap=[(9,0 if front=='star' else 2,3)]*2+[(20,0,6),(30,0 if front=='star' else 2,10),(4,0 if front=='star' else 2,0)]
 ys=((-inv(2)%p,) if front=='star' else (1,2,3,4));rs=tuple(range(12));gs=[];sample=[]
 for g in range(1,200):
  cc=cal(g,0,front)
  if not cc:continue
  gs.append(g);f=cc[1];gr=[[f(y,r) for r in rs] for y in ys]
  mats=[]
  for j,(ng,ny,nr) in enumerate(cap):
   bas=[]
   for y,gg in zip(ys,gr):
    v=ip(rs[:nr+1],[v[j] for v in gg[:nr+1]])
    assert all(int(v(r))==data[j] for r,data in zip(rs,gg))
    bas.append(v)
   vv=[]
   for h in range(nr+1):
    data=[int(v[h]) for v in bas];f0=ip(ys[:ny+1],data[:ny+1]);assert all(int(f0(y))==e for y,e in zip(ys,data));vv.append(f0)
   mats.append(vv)
  sample.append(mats)
  if len(gs)==32:break
 ans=[]
 for j,(ng,ny,nr) in enumerate(cap):
  d={}
  for i in range(ny+1):
   for h in range(nr+1):
    vv=[int(m[j][h][i]) for m in sample];P=ip(tuple(gs[:ng+1]),vv[:ng+1]);assert all(int(P(g))==e for g,e in zip(gs,vv))
    for a,v in enumerate(P.coeffs()):d[a,i,h]=int(v)
  ans.append(ctx.from_dict(d))
 return ans
def uni(f):
 assert f.degrees()[1:]==(0,0)
 return pol([f.to_dict().get((i,0,0),0) for i in range(f.degrees()[0]+1)])
def certificate(B,L):
 h,a,b=B.xgcd(L);assert h==1 and a*B+b*L==1
 return sha256((';'.join(','.join(str(int(k)) for k in w.coeffs()) for w in (B,L,a,b))).encode()).hexdigest()
def vertical(front):
 A,F,T,N,Q=grid(front)
 B=A.resultant(T,2);L=F.resultant(N,2)
 if front=='arithmetic':B,L=Q.resultant(B,1),Q.resultant(L,1)
 H,rem=divmod(uni(B),X**(21 if front=='star' else 42));assert not rem and H[0];L=uni(L)
 print(front,'32 diagonal x',1 if front=='star' else 4,'fifth x 12 hole grid, true s=0 parents',H.degree(),L.degree(),'digest',certificate(H,L))
def fifth():
 # Recover the full Q(g,s,y) coefficients from direct slopes, no formal head graph.
 gs=[];data=[];ss=(0,1,2,3);ys=(7,8,9,10);ctx0=nmod_mpoly_ctx.get(('g','s','y'),p)
 for g in range(1,100):
  fs=[cal(g,s,'arithmetic') for s in ss]
  if not all(fs):continue
  gs.append(g);rows=[]
  for cc in fs:
   a=[cc[0](y)[-1] for y in ys];f=ip(ys[:3],a[:3]);assert all(int(f(y))==v for y,v in zip(ys,a));rows.append(f)
  d=[]
  for i in range(3):
   m=[int(f[i]) for f in rows];f=ip(ss[:3],m[:3]);assert all(int(f(s))==v for s,v in zip(ss,m));d.append(f)
  data.append(d)
  if len(gs)==6:break
 qc=[]
 for i in range(3):
  d={}
  for j in range(3):
   v=[int(h[i][j]) for h in data];f=ip(tuple(gs[:5]),v[:5]);assert all(int(f(g))==u for g,u in zip(gs,v))
   for h,z in enumerate(f.coeffs()):d[h,j,0]=int(z)
  qc.append(ctx0.from_dict(d))
 H,L=[uni(qc[0].resultant(q,1)) for q in qc[1:]]
 print('arithmetic nowhere-null fifth, 6 x 4 x 4 physical pure-tap grid; degrees',H.degree(),L.degree(),'digest',certificate(H,L))
if __name__=='__main__':
 for f in ('star','arithmetic'):vertical(f)
 fifth()
