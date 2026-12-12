from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
_parent=Path(__file__).resolve().parent.parent
_source=_parent / "erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-raw-seven-raw-first-equal-clock-inlet" / "replay.py"
with redirect_stdout(StringIO()):
 _data=run_path(str(_source))
globals().update({key:value for key,value in _data.items()if not key.startswith('__')})


v0,y=sp.symbols('v0 y')
Ta=lambda x:3*x*x-15*x+20
PP=lambda x:x*x-6*x+10
D=(5*a-6)*v0+a*a*(a-2)**2-4*a*(a-1)
q2r=-4*a*(a-1)*(a-2)**2/D
hr=(a*a-2*v0)*q2r/(a-2)**2
er=2+(hr-q2r)/2
er0={e:er,h:hr}
MC=[]
for j in range(5):
 for w in (x,-sp.S.One):
  w1=w.subs(x,1);w2=w.subs(x,2);wa=w.subs(x,a)
  L=(2-x)*w1-(x-1)*w2*2**j/2
  HH=sp.cancel(-(w*(x**(j+1)+q(3,2)*2**j*wh)-harm*L)/(x*(x-1)*(x-2)))
  hp=sp.Poly(HH,x)
  assert hp.degree()<=3
  p0,p1,p2,p3=[hp.nth(k)for k in range(4)]
  r0=p0-h*p2-e*h*p3;r1=p1+e*p2+(e*e-h)*p3
  UV=sp.cancel(((e*(e-2)-h-a*(e-2))*r0+h*(e-2-a)*r1)/(h*(4-2*e+h)))
  G1=sp.cancel((wa*(a**(j+1)+q(3,2)*2**j*W.subs({x:a,v:v0}))-v0*(L.subs(x,a)+(a-1)*(a-2)*UV)).subs(er0,simultaneous=True))
  MC.append(sp.factor(G1))
LC=sp.lcm([sp.denom(f)for f in MC],a,v0)
np=[sp.cancel(f*LC)for f in MC];g=sp.gcd(np,a,v0)
mcp=[sp.cancel(f/g)for f in np]
B0=2*(a-1)*v0+a*a*PP(a)


v0,y=sp.symbols('v0 y')
Ta=lambda x:3*x*x-15*x+20
C0=lambda x:x*x-6*x+10
D=(5*a-6)*v0+a*a*(a-2)**2-4*a*(a-1)
q2r=-4*a*(a-1)*(a-2)**2/D
hr=(a*a-2*v0)*q2r/(a-2)**2
er=2+(hr-q2r)/2
assert sp.cancel(VV.subs(x,a).subs({e:er,h:hr},simultaneous=True)-v0)==0
er0={e:er,h:hr}
Lr0=sp.factor(sp.cancel(l0r.subs(er0,simultaneous=True)))
Lrp=2*a*(a-2)**2/(v0+a*Ta(a))
b0=2*(a-1)*v0+a*a*C0(a)
delta=5*a*(a-2)*v0/(12*b0)
D0y=sp.factor(sp.cancel(out[0].subs({x:y,v:0}).subs(er0,simultaneous=True) - Lr0*K.subs({x:y,v:0})))
Dpy=sp.factor(sp.cancel(Dplus.subs({x:y,v:0}).subs(er0,simultaneous=True) - Lrp*K.subs({x:y,v:0})))
Ebase=(x**5-(fos[0]*basis(x,v))[0])/((x-2)*(v-harm))
Es=[]
for z in [v0,0]:
 Es.append(sp.factor(sp.cancel(Ebase.subs({x:a,v:z}).subs(er0,simultaneous=True)+q(5,4)*(1-Lr0*(y-2)))))
Ep=a-1-q(5,4)*Lrp*(y-2)
E00=sp.factor(sp.cancel(Es[0]- q(5,4)*(a-y)*(Es[1]-Es[0])/delta))
det=sp.factor(sp.cancel(D0y*Ep-Dpy*E00))


QL=next(f for f,k in sp.factor_list(sp.numer(det),a,v0,y)[1]if sp.degree(f,v0)==2 and sp.degree(f,y)==2)


assert sp.cancel(LC/(8*a*(-a*a+2*v0))).is_Rational
assert sp.cancel(g/(v0-harm.subs(x,a))).is_Rational
assert all(sp.Poly(f,v0).degree()<=2 for f in mcp)
D8=v0+a*Ta(a)
assert sp.cancel(Ep-(2*(a-1)*D8-5*a*(a-2)**2*(y-2))/(2*D8))==0
assert sp.cancel(Dpy+y**3*(y-2)*((y-2)**2*D8-a*(a-2)**2*Ta(y))/(6*D8))==0
fac=sp.cancel(det*2*a*D8*D/(y*y*(y-a)**2*(a-1)*(y-2)*QL))
assert fac.is_Rational and fac!=0
print('exact raw marker content, clean10 three-row determinant, and division-free marker equation',flush=True)

def quartic_tools():

 from flint import fmpz,fmpz_poly,fmpq_poly
 from math import lcm,gcd
 def qadd(a,b):return tuple(x+y for x,y in zip(a,b))
 def qsub(a,b):return tuple(x-y for x,y in zip(a,b))
 def qscale(c,a):return tuple(c*x for x in a)
 def qmul(a,b):
  def m(e,f):
   a,b=e;c,d=f
   ac=a*c;bd=b*d
   return ac-179685*bd,(a+b)*(c+d)-ac+989*bd
  e=(a[0],a[2]);f=(a[1],a[3]);g=(b[0],b[2]);h=(b[1],b[3])
  a,b=m(e,g);c,d=m(f,h);i,j=m(qadd(e,f),qadd(g,h))
  return (a-179685*d,i-a-c,b+c+990*d,j-b-d)
 def qm(*args):
  x=args[0]
  for a in args[1:]:x=qmul(x,a)
  return x
 def qdeg(a):return max(x.degree() for x in a)
 def qtr(a,n):return tuple(type(p)(p.coeffs()[:n])for p in a)
 def qrv(a,n):return tuple(type(p)([p[n-i]for i in range(n+1)])for p in a)
 def frac(a):return tuple(fmpq_poly(p.coeffs())for p in a)
 def dq(k,v):
  n=qdeg(k);m=qdeg(v);assert n>=m
  k,v=frac(k),frac(v)
  rk,rv=qrv(k,n),qrv(v,m)
  ep=fmpq_poly([179685,0,-990,0,1])
  lead=fmpq_poly([a[0]for a in rv]);g,u,_=lead.xgcd(ep);assert g.degree()==0
  h=(u/g[0])%ep
  ini=tuple(fmpq_poly([h[i]])for i in range(4))
  two=tuple(fmpq_poly([2*int(i==0)])for i in range(4))
  nn=1;size=n-m+1
  while nn<size:
   nn=min(nn*2,size)
   ini=qtr(qm(ini,qsub(two,qtr(qm(qtr(rv,nn),ini),nn))),nn)
  q=qrv(qtr(qm(qtr(rk,size),ini),size),n-m)
  assert qm(q,v)==k
  return q

 return fmpz,fmpz_poly,fmpq_poly,lcm,gcd,qadd,qsub,qscale,qm,qdeg,dq

def quartic_outer(C,D,E):
 fmpz,fmpz_poly,fmpq_poly,lcm,gcd,qadd,qsub,qscale,qm,qdeg,_=quartic_tools()

 def coeffy(P):
  cs=[ [ {} for i in range(4) ]for _ in range(P.degrees()[2]+1)]
  cd=lcm(*(int(c.denominator)for c in P.to_dict().values()))
  for (a,t,y,s),c in P.to_dict().items():
   assert t==0
   cs[y][a][s]=int(cd*c)
  return [tuple(fmpz_poly([v.get(i,0)for i in range(max(v,default=-1)+1)])for v in row)for row in cs]

 A0,B0=coeffy(D),coeffy(E)
 def prim(H):
  h=gcd(*(int(f.content())for a in H for f in a))
  assert h!=0
  return [tuple(f//h for f in a)for a in H]
 A0,B0=prim(A0),prim(B0)
 n,m=len(A0)-1,len(B0)-1
 assert n==9 and m==40
 cap=m*D.degrees()[3]+n*E.degrees()[3]
 assert cap==702
 Palpha=fmpq_poly([179685,0,-990,0,1])
 zero=tuple(fmpz(0)for i in range(4));one=(fmpz(1),*zero[1:])
 def inv(a):
  abar=(a[0],-a[1],a[2],-a[3])
  f=qm(a,abar)
  assert f[1]==f[3]==0
  e0,e1=f[0],f[2]
  d=e0*e0+990*e0*e1+179685*e1*e1
  assert d!=0
  v=qm(abar,(e0+990*e1,fmpz(0),-e1,fmpz(0)))
  content=gcd(int(d),*(int(x)for x in v))
  return tuple(x//content for x in v),d//content
 def quo(a,b):
  v,d=inv(b);z=qm(a,v)
  assert all(c%d==0 for c in z)
  return tuple(c//d for c in z)
 def quo_poly(a,b):
  if not a:return []
  v,d=inv(b)
  oo=[]
  for x in a:
   z=qm(x,v)
   assert all(c%d==0 for c in z)
   oo.append(tuple(c//d for c in z))
  return oo
 def powN(a,s):
  b=one
  while s:
   if s&1:b=qm(a,b)
   s//=2
   if s:a=qm(a,a)
  return b
 def trim(a):
  while a and a[-1]==zero:a.pop()
  return a
 def prem(a,b):
  a=list(a);n,m=len(a)-1,len(b)-1
  d=n-m+1;c=b[-1]
  while a and len(a)>m:
   k=len(a)-1-m;v=a[-1];d-=1
   a=[qm(x,c)for x in a]
   for j,u in enumerate(b):a[j+k]=qsub(a[j+k],qm(v,u))
   trim(a)
  cc=powN(c,d)
  return [qm(x,cc)for x in a]
 def actual_resultant(a,b):
  n,m=len(a)-1,len(b)-1
  if n<0 or m<0:return zero
  sg=(-1)**(n*m)if n<m else 1
  if n<m:a,b=b,a;n,m=m,n
  d=n-m
  h=[qscale((-1)**(d+1),x)for x in prem(a,b)]
  lc=b[-1];c=qscale(-1,powN(lc,d))
  while h:
   k=len(h)-1
   a,b,m,d=b,h,k,m-k
   beta=qscale(-1,qm(lc,powN(c,d)))
   h=quo_poly(prem(a,b),beta)
   lc=b[-1]
   c=quo(powN(qscale(-1,lc),d),powN(c,d-1)) if d>1 else qscale(-1,lc)
  return qscale(-sg,c)if len(b)==1 else zero
 def formal_resultant(k):
  a=trim([tuple(f(k)for f in co)for co in A0])
  b=trim([tuple(f(k)for f in co)for co in B0])
  if not a or not b:return zero
  r,s=n+1-len(a),m+1-len(b)
  if r and s:return zero
  v=actual_resultant(a,b)
  if r:v=qscale((-1)**(r*m),qm(v,powN(b[-1],r)))
  if s:v=qm(v,powN(a[-1],s))
  return v
 values=[]
 for j in range(cap+1):
  values.append(formal_resultant(j))
  if j%180==0:print('equal raw-first quartic exact scale evaluations',j,flush=True)
 Jv=tuple(fmpz_poly()for i in range(4));basis=fmpz_poly([1]);fac=fmpz(1)
 for j in range(cap+1):
  z=values[0];assert all(q%fac==0 for q in z)
  Jv=qadd(Jv,tuple((q//fac)*basis for q in z))
  fac*=j+1;basis*=fmpz_poly([-j,1])
  values=[qsub(b,a)for a,b in zip(values,values[1:])]
 assert qdeg(Jv)==690
 assert all(tuple(f(k)for f in Jv)==formal_resultant(k)for k in (-1,cap+1))
 J=C.from_dict({(j,0,0,i):int(c)for j,a in enumerate(Jv)for i,c in enumerate(a.coeffs())if c!=0})

 return J


def eq_model(midpoint):
 from flint import fmpq_mpoly_ctx,fmpq
 C=fmpq_mpoly_ctx.get(('alpha','t','y','a'))
 al,tt,Y,A=C.gens();nil=C.constant(0)
 EE=al if midpoint else al**4-990*al*al+179685
 re=lambda x:x%EE
 ha=C.constant(fmpq(1,2))if midpoint else (al+33)/66
 d5=[-1,20,-120,300,-330,132]
 pc=[re(sum((d5[i]*ha**(i-1-j)for i in range(j+1,6)),nil))for j in range(5)]
 P=lambda x:sum((v*x**j for j,v in enumerate(pc)),nil)
 T2=lambda x:3*x*x-15*x+20
 P2=lambda x:x*x-6*x+10
 Vd=re(16*(A-1)*P(tt*A)-A**3*P2(A)*P(2*tt))
 Vn=re(-A*A*P2(A)*(8*P(tt*A)-A*A*T2(A)*P(2*tt)))
 cv=lambda f,n:C.from_dict({(0,0,j,i):fmpq(str(v))for (i,j),v in sp.Poly(sp.Poly(f,v0).nth(n),a,y).terms()})
 def subst(f,n):
  return re(sum((cv(f,j)*Vn**j*Vd**(n-j)for j in range(n+1)),nil))
 mc=[subst(f,2)for f in mcp]
 M0=re(sum((pc[j]*tt**j*(tt*mc[2*j]+ha*mc[2*j+1])for j in range(5)),nil))
 Q=subst(QL,2)
 E00=2*(A-1)*(Vn+A*T2(A)*Vd)-5*A*(A-2)**2*(Y-2)*Vd
 D00=(Y-2)**2*(Vn+A*T2(A)*Vd)-A*(A-2)**2*T2(Y)*Vd
 RR=re(E00*(Y*Y*T2(Y)*P(2*tt)-8*P(tt*Y))-5*P(2*tt)*Y*Y*(Y-2)*D00)
 def dv(f,g):
  q,r=divmod(f,g);assert re(r)==0
  return re(q)
 K=dv(8*P(tt*A)-A*A*T2(A)*P(2*tt),A-2)
 MM0=dv(M0,A*A*(A-2)**3)
 def tc(f,k):
  return C.from_dict({(l,0,j,i):v for (l,t0,j,i),v in f.to_dict().items()if t0==k})
 KK=tc(K,4); MM=nil
 assert KK==-5280*A*A*(A-4)
 while MM0!=0 and MM0.degrees()[1]>=4:
  n=MM0.degrees()[1]
  z=dv(tc(MM0,n),KK)*tt**(n-4)
  MM+=z
  MM0=re(MM0-z*K)
  assert MM0==0 or MM0.degrees()[1]<n
 assert MM0==0
 QQ=dv(Q,A**3*(A-2)**4)
 RR0=dv(RR,(Y-2)*(Y-A)*A*(A-2)**3)
 H0=re(QQ.resultant(RR0,'y'))
 print('exact marker and clean10 forms',MM.degrees()[1:],QQ.degrees()[1:],RR0.degrees()[1:],H0.degrees()[1:],flush=True)
 assert [f.degrees()[1:]for f in (MM,QQ,RR0,H0)]==[(9,0,9),(8,2,10),(8,3,4),(40,0,38)]
 if midpoint:J=MM.resultant(H0,'t')
 else:
  trans=lambda f:C.from_dict({(l,0,t,k):v for (l,t,j,k),v in f.to_dict().items()})
  J=quartic_outer(C,trans(MM),trans(H0))
 assert J.degrees()[1:]==(0,0,690)
 G=A**168*(A-1)**2*(A-2)**24*P2(A)**64*(A*A-5*A+8)**4
 JV=dv(J,G)
 print('exact untrimmed scale projection 690; obviously ineligible degree',G.degrees()[3], 'remaining',JV.degrees()[3],flush=True)
 return C,al,tt,Y,A,EE,re,MM,QQ,RR0,H0,J,G,JV,Vd,Vn,pc,P

def exact_witnesses(midpoint,C,al,t,Y,A,ee,re,M,Q,R,H,J,G,JV,Vd,Vn,pc,P):
 from flint import fmpq_poly
 nil=C.constant(0)
 def ck(f,i,k):
  w={}
  for key,v in f.to_dict().items():
   if key[i]==k:
    n=list(key);n[i]=0;w[tuple(n)]=v
  return C.from_dict(w)
 def rem_t(f,g):
  k=g.degrees()[1];lead=ck(g,1,k)
  assert all(x==0 for x in lead.degrees())
  lead=lead.to_dict()[(0,0,0,0)]
  while f!=0 and f.degrees()[1]>=k:
   n=f.degrees()[1]
   nw=re(f-ck(f,1,n)*t**(n-k)*g/lead)
   assert nw==0 or nw.degrees()[1]<n
   f=nw
  return f
 def dv(F,D):
  Q,r=divmod(F,D);assert re(r)==0
  return re(Q)
 at=lambda f,k,x:f.compose(*[x if i==k else y for i,y in enumerate((al,t,Y,A))])
 def prem_a(f,g,mod):
  f=rem_t(f,mod);g=rem_t(g,mod)
  k=g.degrees()[3];ld=ck(g,3,k);assert k==3 and ld!=0
  while f!=0 and f.degrees()[3]>=k:
   n=f.degrees()[3]
   f=rem_t(re(ld*f-ck(f,3,n)*A**(n-k)*g),mod)
   assert f==0 or f.degrees()[3]<n
  return f,ld
 fc=A*A-2*A-2
 assert at(M,1,nil)%fc==0 and at(H,1,nil)%fc==0
 fm,fh=at(M,3,C.constant(5)),at(H,3,C.constant(5))
 assert fm.degrees()[1:]==(7,0,0) and fh.degrees()[1:]==(38,0,0)
 crit=re(sum(((j+1)*pj*(2*t)**j for j,pj in enumerate(pc)),nil))
 Vstar=dv(Vd-8*(A-2)*crit,(A-2)**2)
 p2=P(2*t);Ps=dv(P(t*A)-p2,A-2)
 assert p2.degrees()[1:]==crit.degrees()[1:]==(4,0,0)
 assert Ps.degrees()[1:]==Vstar.degrees()[1:]==(4,0,3)
 h1=re(p2.resultant(Ps,'t'));h2=re(crit.resultant(Vstar,'t'))
 assert h1.degrees()[1:]==h2.degrees()[1:]==(0,0,12)
 hleads=[]
 for G0,T0 in ((Ps,p2),(Vstar,crit)):
  for F0 in (M,at(Q,2,C.constant(2)),at(R,2,C.constant(2))):
   res,ld=prem_a(F0,G0,T0)
   assert res==0
  hleads.append(ld)
 Z0=dv(8*(A-1)*P(t*A)-A*A*(A*A-6*A+10)*p2,A-2)
 assert Z0.degrees()[1:]==(4,0,4)
 E=(A-1)*Vn+A*A*(3*A*A-13*A+15)*Vd
 assert E==re(5*A*A*(A-2)**3*Z0)
 assert re(at(Q,2,nil)*A**3*(A-2)**4-(-4*(-A*A*Vd+2*Vn)*E))==0
 assert re(at(R,2,nil)*2*A*A*(A-2)**3-(-16*P(nil)*E))==0
 J0=re(M.resultant(Z0,'t'))
 assert J0.degrees()[1:]==(0,0,72)
 U0=dv(J0,A**18*(A*A-6*A+10)**8)
 def field_quot(P,F):
  if midpoint:return dv(P,F)
  def extract(f):
   W=[{} for i in range(4)]
   for (l,j,k,i),z in f.to_dict().items():
    assert j==k==0
    W[l][i]=z
   return tuple(fmpq_poly([p.get(i,0)for i in range(max(p,default=-1)+1)])for p in W)
  _,_,_,_,_,_,_,_,_,_,dq=quartic_tools()
  Q=dq(extract(P),extract(F))
  return C.from_dict({(l,0,0,i):v for l,p in enumerate(Q)for i,v in enumerate(p.coeffs())if v!=0})
 Jy=field_quot(U0,h1)
 assert Jy.degrees()[1:]==(0,0,26) and re(Jy*h1-U0)==0
 E0=re(re(re(fc**2*(A-5)**8*h1**8)*h2)*Jy)
 assert E0.degrees()[1:]==(0,0,146)
 Jo=field_quot(JV,E0)
 assert Jo.degrees()[1:]==(0,0,214) and re(Jo*E0-JV)==0
 print('exact scale factors: physical guards 330; zero t 4; infinity 8; marker poles 96 and 12; zero y 26; ordinary 214',flush=True)
 return fc,fm,fh,p2,Ps,crit,Vstar,h1,h2,hleads,Z0,Jy,Jo,E0

def equal_clean11(p,eta,F,Z,t,a,y):
 from itertools import permutations,combinations
 from math import prod
 iv=lambda j:pow(j%p,-1,p)
 z=Z.gen();u=F(0);v1=F(1)
 coefficients=[-1,20,-120,300,-330,132]
 pc=[F(sum(coefficients[i]*pow(eta,i-1-j,p)for i in range(j+1,6)))for j in range(5)]
 P=lambda x:sum((v*x**i for i,v in enumerate(pc)),u)
 FF=lambda x:x*sum((F(v)*x**i for i,v in enumerate(coefficients)),u)
 T=lambda x:3*x*x-15*x+20
 J2=lambda x:x*x-6*x+10
 f=lambda x:x*x*(2-x)
 wh=lambda x:x*x*(x-1)*(3*x-7)*iv(3)
 qv=P(2*t)
 Ua=P(t*a)
 Vd=16*(a-1)*Ua-a**3*J2(a)*qv
 Vn=-a*a*J2(a)*(8*Ua-a*a*T(a)*qv)
 if any(v==0 for v in (t,qv,Ua,Vd,Vn,a,a-1,a-2,y,y-2,y-a)):return ('early guard',)
 V=Vn/Vd
 dd=V+a*T(a); bb=2*(a-1)*V+a*a*J2(a); dh=V-f(a); lv=(5*a-6)*V+a*a*(a-2)**2-4*a*(a-1)
 if any(v==0 for v in (dh,dd,bb,lv)):return ('paid coefficient guard',)
 q2=-4*a*(a-1)*(a-2)**2/lv
 h=(a*a-2*V)*q2/(a-2)**2;e=2+(h-q2)*iv(2)
 qpol=z*z-e*z+h;qa=qpol(a);q1=qpol(F(1))
 if any(v==0 for v in (h,q2,qa,q1,e*e-4*h)):return ('harmonic guard',)
 assert V==f(a)-4*(a-1)*qa/q2
 w0=lambda x,v:(-x**3*T(x)+(14-3*x*x-3*x)*v)*iv(12)
 wclean=lambda x:-F(2)*iv(3)*x*P(t*x)/qv
 w8=w0(a,V);w9=wclean(a);wy=wclean(y)
 assert w9==-a**4*J2(a)*dd/(12*bb)
 assert (w9-w0(a,u))/(a*a*(a-2)**2)==5*a*(a-2)*V/(12*bb)
 nu=-F(3)*iv(2)*t*t*qv;th=F(eta)/t
 lin=(2-z)*FF(t)-(z-1)*FF(2*t)/4
 rhs=-FF(t*z)+nu*(z-th)*wh(z)+f(z)*lin
 d,rr=divmod(rhs,z*(z-1)*(z-2))
 assert rr==0
 rem=d%qpol
 m0,m1=rem[0],rem[1]
 uv=((e*(e-2)-h-a*(e-2))*m0+h*(e-2-a)*m1)/(h*q2)
 if FF(t*a)!=V*(lin(a)+(a-1)*(a-2)*uv)+nu*(a-th)*w8:
  return ('raw marker mismatch',)
 B=lambda x,v:[x,x*x,x**3,v,x**4+iv(5)*(x-1)*v]
 g=lambda x,v:[iv(2)*(x*x-v),iv(3)*(x**3-v),iv(4)*(x**4+(x-2)*v),(1-x)*v,iv(5)*(x**5+(x*x+x-3)*v)]
 xo=[F(1),F(2),F(2)];vo=[F(1),F(-4),u];wo=[u,u,-F(4)*iv(3)]
 def fits(first,qpoly):
  r=qpoly%qpol
  return list(first)+[r[0],r[1]]
 H=B(z,f(z))
 A=[fits(v,H[j])for j,v in enumerate(zip(*(B(a,b)for a,b in zip(xo,vo))))]
 M=[list(r)+[F(int(i==j))for j in range(5)]for i,r in enumerate(A)]
 for j in range(5):
  k=next(i for i in range(j,5)if M[i][j]!=0)
  M[k],M[j]=M[j],M[k];dj=M[j][j];M[j]=[a/dj for a in M[j]]
  for i in range(5):
   if i!=j:
    kj=M[i][j];M[i]=[a-kj*b for a,b in zip(M[i],M[j])]
 ivm=[r[5:]for r in M];dp=lambda a,b:sum((x*y for x,y in zip(a,b)),u)
 fit=lambda a:[dp(a,b)for b in zip(*ivm)]
 U=fit(fits([(x-1)*v for x,v in zip(xo,vo)],(z-1)*f(z)))
 oo=[fit(fits([x**5 for x in xo],z**5)),fit(fits([x*x*v for x,v in zip(xo,vo)],z*z*f(z))),fit(fits(wo,wh(z)))]
 sc=lambda j,x:iv(6)*x**6 if j==0 else u
 W0=lambda x,v:dp(U,g(x,v))
 K=(a-2)*w8-V*(-(a-1)*(3*a-7)*iv(3)+(V-f(a))*iv(12))
 assert K==-dh*dd*iv(12) and K!=0
 Qq=(z-1)*qpol
 fq=f(z);gq,ia,_=fq.xgcd(Qq)
 assert gq==Z([v1])
 L=[]
 for j,fo in enumerate(oo):
  L2=F((-1,3,0)[j])
  def Cor(x,v):
   return dp(fo,g(x,v))-sc(j,x)-L2*W0(x,v)
  pc=(Cor(z,fq)*ia)%Qq
  pc=pc+(Cor(F(2),F(-4))/(-4)-pc(F(2)))*Qq/q2
  assert pc.degree()<=3
  slope=(Cor(a,V)-V*pc(a))/K
  L.append(L2+slope*(z-2))
 assert L[0]+L[1]==F(2)+ (2*a*(a-2)**2/dd)*(z-2)
 assert iv(2)*3*(L[0]+L[1])+L[2]==z+1
 slots=[(a,V,w8),(a,u,w9),(y,u,wy)]
 R0=[(x-1)*v-dp(U,B(x,v))for x,v,w in slots]
 RR=[]
 for j,f0 in enumerate(oo):
  vs=[(x**5,x*x*v,w)[j]-dp(f0,B(x,v))-L[j]*d for (x,v,w),d in zip(slots,R0)]
  RR.append(vs+[dp(f0,g(z,u))-sc(j,z)-L[j]*W0(z,u)])
 RR.append([nu*(z-th)*d for d in R0]+[nu*(z-th)*W0(z,u)-FF(t*z)])
 det=lambda A:sum(((-1)**sum(a>b for i,a in enumerate(v)for b in v[i+1:])*prod(A[i][j]for i,j in enumerate(v))for v in permutations(range(len(A)))),Z([]))
 for ii in combinations(range(4),3):
  if det([[RR[i][j]for j in (0,1,3)]for i in ii])(y)!=0:return ('clean10 row mismatch',)
 pr=F(1-eta);F1=FF(1-z);assert F1%(z-pr)==0;F3=F1//(z-pr)
 Lq=sum((F1[i]*sum((z**(i-j-1)*iv(j+1)for j in range(i)),Z([]))for i in range(1,7)),Z([]))-(F1-1)//z*iv(42)
 e4=(z-1)*(z-1+2*t)*(z-1+a*t)*(z-1+y*t)
 a0=z*z*(z-pr)*Lq*e4%F3;b0=z*a0%F3;c0=z*b0%F3
 coef=lambda f,i:f[i]if i<=f.degree()else u
 k=coef(a0,3)*coef(b0,4)-coef(a0,4)*coef(b0,3)
 if k==0:return ('Cauchy degenerate',)
 A3=(coef(a0,3)*coef(c0,4)-coef(a0,4)*coef(c0,3))/k
 B3=(coef(b0,3)*coef(c0,4)-coef(b0,4)*coef(c0,3))/k
 H=((1-t*z)**2-A3*(1-t*z)+B3)/(t*t)
 return ('clean11 gcd',H.gcd(det(RR)).degree())

def at_good_place(midpoint,C,al,t,Y,A,ee,re,MM,QQ,R,H,J,G,JV,Vd,Vn,pc,P,fc,fm,fh,p2,Ps,crit,Vstar,h1,h2,hleads,Z0,Jy,Jo,E0):
 from flint import fmpq,fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
 from collections import Counter
 P0=1697
 eta=849 if midpoint else 216; a0=0 if midpoint else (66*eta-33)%P0
 if not midpoint:
  assert (a0**4-990*a0*a0+179685)%P0==0 and (4*a0**3-1980*a0)%P0!=0
 FP=fmpz_mod_poly_ctx(P0);C0=fmpz_mod_mpoly_ctx.get(('t','y','a'),modulus=P0)
 tu,yu,au=C0.gens()
 def fq(v):
  return int(v.numerator)*pow(int(v.denominator),-1,P0)%P0
 def mp(f):
  cs={}
  for (i,j,k,l),v in f.to_dict().items():
   key=(j,k,l);cs[key]=(cs.get(key,0)+fq(v)*pow(a0,i,P0))%P0
  return C0.from_dict(cs)
 def univ(f,j):
  cs=[0]*(f.degrees()[j]+1)
  for k,v in f.to_dict().items():
   assert all(s==0 for i,s in enumerate(k)if i!=j)
   cs[k[j]]=int(v)
  return FP(cs)
 Mf,Qf,Rf,Hf=map(mp,(MM,QQ,R,H))
 js=univ(mp(J),2); vs=univ(mp(G),2)
 assert js.degree()==690 and vs.degree()==330
 assert js.monic()==univ(Mf.resultant(Hf,'t'),2).monic()
 factors=[univ(mp(f),2)for f in (fc,A-5,h1,h2,Jy,Jo)]
 ds=[2,1,12,12,26,214];mm=(2,8,8,1,1,1)
 assert [f.degree()for f in factors]==ds
 for i,f in enumerate(factors):
  assert f.gcd(f.derivative()).degree()==0 and f.gcd(vs).degree()==0
  assert all(f.gcd(ff).degree()==0 for ff in factors[:i])
 whole=vs
 for f,m in zip(factors,mm):whole*=f**m
 assert whole.monic()==js.monic() and univ(mp(E0),2).degree()==146
 print('host',eta,': full scale leader and six disjoint characteristic-zero factors verified',flush=True)
 f5,g5=map(lambda F:univ(mp(F),0),(fm,fh))
 assert [f5.degree(),g5.degree()]==[7,38] and f5.gcd(g5).degree()==0
 Tguards=[]
 for F0,G0,ld in zip((p2,crit),(Ps,Vstar),hleads):
  f=univ(mp(F0),0);g=univ(mp(ld),0)
  assert f.degree()==4 and f.gcd(g).degree()==0
  Tguards.append((mp(F0),mp(G0)))
 for i in (0,2,3,4,5):
  actual=Counter()
  for ff,m in factors[i].factor()[1]:
   assert m==1
   F=fq_default_ctx(modulus=ff,var='a');Z=fq_default_poly_ctx(F);a=F.gen()
   def local(f,j,ts=None):
    cc=[F(0)]*(f.degrees()[j]+1)
    for (s,k,l),v in f.to_dict().items():
     cc[(s,k,l)[j]]+=F(int(v))*a**l*(F(1)if ts is None else ts**s)
    return Z(cc)
   m,h=map(lambda f:local(f,0),(Mf,Hf));u=m.gcd(h)
   assert [m.degree(),h.degree(),u.degree()]==[9,40,1]
   if i==0:
    assert u==Z.gen()
    actual['zero t']+=ff.degree()
    continue
   if i in (2,3):
    f,g=(local(M,0)for M in Tguards[i-2])
    assert f.degree()==4 and f.gcd(g)==u
    actual['marker pole']+=ff.degree()
    continue
   t=-u[0]/u[1]
   q,r=map(lambda f:local(f,1,t),(Qf,Rf));v=q.gcd(r)
   assert [q.degree(),r.degree(),v.degree()]==[2,3,1]
   if i==4:
    assert m.gcd(local(mp(Z0),0))==u and v==Z.gen()
    actual['zero y']+=ff.degree()
    continue
   y=-v[0]/v[1]
   case=equal_clean11(P0,eta,F,Z,t,a,y)
   assert case in (('clean10 row mismatch',),('clean11 gcd',0))
   actual[case[0]]+=ff.degree()
  assert actual=={0:{'zero t':2},2:{'marker pole':12},3:{'marker pole':12},4:{'zero y':26},5:{'clean10 row mismatch':77,'clean11 gcd':137}}[i]
 print('host',eta,': exact witnesses remove 2 zero-scale, 12+12 pole and 26 zero-clock sites; true a=5 pair is coprime',flush=True)
 print('host',eta,': all 214 ordinary sites excluded, 77 at clean10 and 137 at clean11',flush=True)

assert sp.Poly(x**4-990*x*x+179685,x).is_irreducible
for midpoint in (True,False):
 m=eq_model(midpoint)
 g=exact_witnesses(midpoint,*m)
 at_good_place(midpoint,*m,*g)
