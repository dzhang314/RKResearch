# Clean10 conic-slope recovery and exact removal of its vanishing leader.

from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
prefix=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
  _base=run_path(str(next(prefix.glob('*shared-marker-clean-seven-nonzero-raw-nine-conic-zero-tap/replay.py'))))
globals().update({n:v for n,v in _base.items()if not n.startswith('__')})

# z0,r0 repurposed as R,P; u0 is the clean receiver.
RR=Rat(z0); PP=Rat(r0); y=Rat(u0)
s01=(s0,s1);s00=(s0,s0);s10=(s1,s0)
def a2(a,b):return a[0]+b[0],a[1]+b[1]
def s2r(c,a):return c*a[0],c*a[1]
def b2r(a,b):return a2(a,s2r(-1,b))
def m2r(a,b):
 k=a[1]*b[1]
 return a[0]*b[0]-PP*k,a[0]*b[1]+a[1]*b[0]+RR*k
def d2r(a,b):
 v=s00
 for x,Y in zip(a,b):v=a2(v,s2r(x,Y))
 return v
x2=m2r(s01,s01);x3=m2r(x2,s01);x4=m2r(x3,s01);x5=m2r(x4,s01)
ff=-Rat(sym(F1),(S0-2)*sym(Hx))
Vpair=s2r(ff,b2r(s2r(Rat(D0p),x3),s2r(Rat(N0p),x2)))
drv=m2r(b2r(s01,s10),Vpair)
bp=[s01,x2,x3,Vpair,a2(x4,s2r(fmpq(1,5),drv))]
rhs=[s2r(fmpq(1,2),b2r(x2,Vpair)),s2r(fmpq(1,3),b2r(x3,Vpair)),s2r(fmpq(1,4),a2(x4,m2r(b2r(s01,(s2,s0)),Vpair))),s2r(-1,drv),s2r(fmpq(1,5),a2(x5,m2r(b2r(a2(x2,s01),(Rat(3),s0)),Vpair)))]
Wpair=d2r(UU,rhs)
Ure=b2r(drv,d2r(UU,bp))
ar=[x5,m2r(x2,Vpair),Wpair]
co0=[fit(v)for v in [[x**5 for x in X],[x*x*u for x,u in zip(X,V)],W]]
E0=[b2r(el,d2r(h,bp))for el,h in zip(ar,co0)]
LN=[]
for i,F in enumerate(co0):
 t0=(dp(F,g(s2,s0))-(s2**6/6 if i==0 else s0))/W[2]
 ts=(dp(F,g(S,s0))-(S**6/6 if i==0 else s0))/W[4]
 LN.append(((S-z)*t0+(z-2)*ts)/(S-2))

# Rational conic parametrization, with z0 reused as sigma.
c=co(S2,0,2);b=co(co(S2,0,1),1,1);a=co(co(S2,0,0),1,2)
s=co(co(S2,0,1),1,0);e=co(co(S2,0,0),1,1);f=co(co(S2,0,0),1,0)
assert S2==c*z0*z0+b*z0*r0+a*r0*r0+s*z0+e*r0+f
assert c*N0p*N0p+s*N0p*D0p+f*D0p*D0p==0
B=2*c*N0p+s*D0p;E=b*N0p+e*D0p
ppp=-B*z0-E
qqq=c*z0*z0+b*z0+a
Rmap=Rat(N0p*qqq+z0*ppp,D0p*qqq);Pmap=Rat(ppp,D0p*qqq)
cn0=C.constant(0);cn1=C.constant(1)
def mapk(f):
 out=[]
 for a in range(f.degrees()[0]+1):out.append([co(co(f,0,a),1,b)for b in range(f.degrees()[1]+1)])
 d0=len(out)-1;d1=len(out[0])-1
 RR=[Rmap.n**i*Rmap.d**(d0-i)for i in range(d0+1)]
 PP=[Pmap.n**i*Pmap.d**(d1-i)for i in range(d1+1)]
 v=sum((RR[i]*PP[j]*a for i,b in enumerate(out)for j,a in enumerate(b)if a!=0),cn0)
 return Rat(v,Rmap.d**d0*Pmap.d**d1)
assert mapk(S2).n==0
def saturated(a,b):
 while True:
  h=a.gcd(b)
  if h.degrees()==(0,0,0,0):return a.degrees()==(0,0,0,0)
  a=a//h
oldS=S0*(S0-1)*(S0-2)*D0p*T0*(3*S0*S0-13*S0+18)*(3*S0*S0-13*S0+16)
rpole=qqq.resultant(ppp,'z')
assert rpole!=0 and saturated(rpole,oldS)
print('raw-pair conic parameter: every actual denominator is guarded',flush=True)

det=lambda a,b:a[0]*b[1]-a[1]*b[0]
assert (det(E0[0],Ure)-Rat(5*r0*(1-z0+r0)*(4-2*z0+r0)*(S0*S0-S0*z0+r0))).n==0
W0=Wa(y,s0)
old=u0*(u0-2)*(u0-S0)
for x,w in ((s0,s0),(s2,W[2]),(S,W[4])):assert (Wa(x,s0)-w).n==0
assert all(d.at(y).n%old==0 for d in Ds)
def cp(f):return mapk(f.n)/mapk(f.d)
pol=[]
for j in (1,2):
 a=det(E0[j],Ure)/det(E0[0],Ure)
 b=det(E0[0],E0[j])/det(E0[0],Ure)
 dp=Ds[j].at(y)-a*Ds[0].at(y)
 wp=a*LN[0].at(y)+b-LN[j].at(y)
 A,B=cp(dp/Rat(old)),cp(wp)
 lcmD=(A.d//A.d.gcd(B.d))*B.d
 g1,g2=A.n*(lcmD//A.d),B.n*(lcmD//B.d)
 gg=g1.gcd(g2)
 g1,g2=g1//gg,g2//gg
 qd=Rat(lcmD,T0*D0p*(N0p*z0-D0p))
 assert gg.degrees()==qd.n.degrees()==qd.d.degrees()==(0,0,0,0) and qd.n!=0
 assert g1.degrees()==(1,0,9,3) and g2.degrees()==(1,0,9,1)
 pol.append((g1,g2))
J=pol[0][0]*pol[1][1]-pol[1][0]*pol[0][1]


jcoef=next(h for h,m in J.factor()[1]if h.degrees()[0]==1 and h.degrees()[3]==3)
jp0,jp1=[co(jcoef,0,i)for i in (0,1)]
DJ=Rat(J,jcoef*u0*T0*D0p*(N0p*z0-D0p))
assert DJ.n.degrees()==DJ.d.degrees()==(0,0,0,0) and DJ.n!=0
print('the original clean-tenth grade equations are linear in the conic slope after the driver value is fixed',flush=True)

Wzero=Wa(y,s0)
S5=3*S0**5-28*S0**4+117*S0**3-260*S0**2+288*S0-104
J5y=(27*S0**4-141*S0**3+386*S0**2-462*S0+780)/262
f2=9*S0*S0-46*S0+60
assert 46**2-4*9*60<0
rlead=jp0.resultant(jp1,'u')
rnorm=Rat(rlead,(S0-3)*(3*S0-5)*f2*S5*D0p**3*T0**5*S0**8*(S0-2)**11)
assert rnorm.n.degrees()==rnorm.d.degrees()==(0,0,0,0) and rnorm.n!=0
for x,v in ((3,u0-4),(fmpq(5,3),u0)):
 x=C.constant(x)
 a,b=jp0.compose(z0,r0,x,u0),jp1.compose(z0,r0,x,u0)
 assert a.gcd(b)==v
from flint import fmpq_poly
ep=asqp(S5)
assert len(ep.factor()[1])==1 and ep.factor()[1][0][1]==1
def cv(f):return [asqp(co(f,3,j))%ep for j in range(f.degrees()[3]+1)]
def dmod(a,b):
 a=list(a)
 d,u,_=b[-1].xgcd(ep)
 assert d.degree()==0 and d[0]!=0
 iv=(u/d[0])%ep
 while len(a)>=len(b):
  k=len(a)-len(b);c=(iv*a[-1])%ep
  for j,t in enumerate(b):a[k+j]=(a[k+j]-c*t)%ep
  while a and a[-1]==0:a.pop()
 return a
a,b=map(cv,(jp0,jp1))
while b:a,b=b,dmod(a,b)
d,u,_=a[-1].xgcd(ep)
assert len(a)==2 and [(v*u/d[0])%ep for v in a]==[-asqp(J5y),fmpq_poly([1])]
print('exact slope-leader degeneracy gives only (S,y)=(3,4) or the quintic clock field',flush=True)
# Recover the actual clean driver except on the explicit common-determinant curve.
fs=lambda g:co(g,0,0)*jp1-co(g,0,1)*jp0
Zg=[]
for a,b in pol:
 dd,ww=fs(a),fs(b)
 gd=dd.gcd(ww)
 Fg=next(h for h,m in gd.factor()[1]if h.degrees()[3]>0)
 assert Fg.degrees()==(0,0,6,3)
 z0q=Rat(gd,Fg*S0*T0*D0p*(S0-2)**2)
 assert z0q.n.degrees()==z0q.d.degrees()==(0,0,0,0) and z0q.n!=0
 Zg.append((dd//gd,ww//gd,Fg))
aa,bb,Delta=Zg[0]
av,bv,Dv=Zg[1]
assert Delta.gcd(Dv).degrees()==(0,0,0,0) and aa*bv==av*bb
contact=Delta.resultant(Dv,'u')
j13=next(a for a,m in contact.factor()[1]if a.degrees()[2]==13)
cr=Rat(contact,j13*S5*D0p*T0**2*S0**4*(S0-2)**4)
assert cr.n.degrees()==cr.d.degrees()==(0,0,0,0) and cr.n!=0
ep=asqp(j13)
assert len(ep.factor()[1])==1 and ep.factor()[1][0][1]==1
a,b=map(cv,(Delta,Dv))
while b:a,b=b,dmod(a,b)
d,u,_=a[-1].xgcd(ep)
assert len(a)==2
yc=-(a[0]*u/d[0])%ep
def eval_field(f,x,y):
 out=fmpq_poly();sv=fmpq_poly([0,1])
 for (i,j,k,l),a in f.to_dict().items():
  assert j==0
  out=(out+a*x**i*sv**k*y**l)%ep
 return out
def inv_field(x):
 d,u,_=x.xgcd(ep)
 assert d.degree()==0 and d[0]!=0
 return (u/d[0])%ep
st=-(eval_field(jp0,fmpq_poly(),yc)*inv_field(eval_field(jp1,fmpq_poly(),yc)))%ep
assert eval_field(ppp,st,yc)==0 and eval_field(qqq,st,yc)!=0
print('driver-rank contacts: the only new degree-thirteen field forces the exact raw clock product to vanish',flush=True)

Bstar=-3*S0*S0+2*S0*u0+11*S0-5*u0-10
zstar=u0*(u0-2)*(2*u0-5)-S0*(3*u0*u0-15*u0+20)
g=Rat(bb,S0*Bstar)
assert g.n.degrees()==g.d.degrees()==(0,0,0,0) and g.n!=0
bpole=Rat(aa.resultant(Bstar,'u'),(S0-3)*f2*(S0-2)**2*(3*S0-5)**2)
assert bpole.n.degrees()==bpole.d.degrees()==(0,0,0,0) and bpole.n!=0
assert (Wa(y,s0)-Rat(old)*Rat(aa,bb)-Rat(-u0**3*T0*zstar,12*S0*Bstar)).n==0
print('the familiar paired driver formula is exact at every actual clean tenth in the chart',flush=True)


Xx=s01
xpower=[s10]
for j in range(1,8):xpower.append(m2r(xpower[-1],Xx))
g1=b2r(Xx,s10);g2=b2r(Xx,(s2,s0));gS=b2r(Xx,(S,s0))
G=m2r(m2r(g1,g2),gS);Ag=m2r(Vpair,G)
L1=s2r(s1/(S-1),m2r(g2,gS))
L2=s2r(s1/(2-S),m2r(g1,gS))
LS=s2r(s1/((S-1)*(S-2)),m2r(g1,g2))
det=lambda a,b:a[0]*b[1]-a[1]*b[0]
c1=-det(m2r(Vpair,L1),Ag)
c2=det(m2r(Vpair,L2),Ag);cS=det(m2r(Vpair,LS),Ag)
ci=(S**3*T/8+fmpq(3,2)*W[3])/V[3]
c2t=fmpq(3,2)*det(m2r(Xx,Wpair),Ag)+c2-S*ci*cS
c2e=-fmpq(3,2)*det(Wpair,Ag)-c2/2+ci*cS
c3t=[det(xpower[j+2],Ag)for j in range(5)]
c3e=[-det(xpower[j+1],Ag)for j in range(5)]
Mcoef=[c1,c2t,c2e,*c3t,*c3e]
dc=C.constant(1)
for h in Mcoef:dc=(dc//dc.gcd(h.d))*h.d
mm=[v.n*(dc//v.d)for v in Mcoef]
g=mm[0]
for v in mm[1:]:g=g.gcd(v)
mm=[v//g for v in mm]
for a,b in ((g,r0*sym(F1)),(dc,(S0-1)*(S0-2)**2*sym(Hx)**2)):
 v=Rat(a,b)
 assert v.n.degrees()==v.d.degrees()==(0,0,0,0) and v.n!=0

from flint import fmpz_mod_poly_ctx,fq_default_poly_ctx,fq_default_ctx
from collections import Counter
def probes(p,et,ss):
 P0=fmpz_mod_poly_ctx(p);X=P0.gen()
 pc=[-1,20,-120,300,-330,132]
 pp=[sum(pc[i]*pow(et,i-1-j,p)for i in range(j+1,6))%p for j in range(5)]
 assert P0(pc)(et)==0 and P0(pc).derivative()(et)!=0
 a=(66*et-33)%p
 aq=P0([179685,0,-990,0,1])
 assert et==pow(2,-1,p) or (aq(a)==0 and aq.derivative()(a)!=0)
 qp=P0([-104,288,-260,117,-28,3])
 if ss!=3:assert qp(ss)==0 and qp.derivative()(ss)!=0
 p2=P0(pp);qc=3*ss*ss-15*ss+20
 yy=4 if ss==3 else ((27*ss**4-141*ss**3+386*ss*ss-462*ss+780)*pow(262,-1,p))%p
 if ss in (0,1,2) or yy in (0,2,ss):return ('old',)
 K=8*p2(ss*X)-ss*ss*qc*p2(2*X)
 if K.degree()!=4 or K.gcd(K.derivative()).degree()>0:return ('bad K',K.degree(),K.gcd(K.derivative()).degree())
 Cnt=Counter()
 for k,m in K.factor()[1]:
  F=fq_default_ctx(modulus=k,var='t');Z=fq_default_poly_ctx(F)
  t=F.gen()
  def ev(f,a=(0,0,ss,yy)):
   v=F(0)
   for e,c in f.to_dict().items():
    u=F((int(c.numerator)%p)*pow(int(c.denominator)%p,-1,p)%p)
    for e0,b in zip(e,a):
     if e0:u*=(b if isinstance(b,type(t)) else F(b))**e0
    v+=u
   return v
  def er(f,a=(0,0,ss,yy)):
   x,y=ev(f.n,a),ev(f.d,a)
   return None if y==0 else x/y
  def H(x):return sum((F(c)*x**i for i,c in enumerate(pp)),F(0))
  g=pow(3,-1,p)*2
  if H(2*t)==0:return ('P2',k.degree())
  omega=(-g*yy*H(t*yy)/H(2*t)-er(Wzero))/F(yy*(yy-2)*(yy-ss))
  d0,w0=pol[0];d1,w1=pol[1]
  Aq=[]
  for d,w in ((d0,w0),(d1,w1)):
   Aq.append([ev(co(d,0,i))+omega*ev(co(w,0,i))for i in (0,1)])
  if Aq[0][0]*Aq[1][1]-Aq[1][0]*Aq[0][1]!=0:
   Cnt['clean eqs']+=k.degree();continue
  A=next((a for a in Aq if a[1]!=0),None)
  if A is None:
   if any(a[0]!=0 for a in Aq):Cnt['clean const']+=k.degree();continue
   Cnt['vanished all']+=k.degree();continue
  sl=-A[0]/A[1]
  assert all(a[0]+sl*a[1]==0 for a in Aq)
  R=er(Rmap,(sl,0,ss,yy));P=er(Pmap,(sl,0,ss,yy))
  if R is None or P is None:
   Cnt['pole']+=k.degree();continue
  rd=[P,R*R-4*P,P-R+1,P-2*R+4,P-ss*R+ss*ss]
  f1,h=ev(sym(F1),(R,P,ss,0)),ev(sym(Hx),(R,P,ss,0))
  if any(v==0 for v in [*rd,f1,h]):
   bad=tuple(i for i,v in enumerate([*rd,f1,h])if v==0)
   Cnt[('guard collision',bad)]+=k.degree();continue
  cs=[ev(f,(R,P,ss,0))for f in mm]
  rawval=cs[0]*(t-et)*H(t)+(cs[1]*t+cs[2]*et)*H(2*t)+sum((pp[j]*t**j*(t*cs[3+j]+et*cs[8+j])for j in range(5)),F(0))
  Cnt['raw nonzero' if rawval!=0 else 'raw remains']+=k.degree()
 return dict(Cnt)


from math import isqrt
assert all(isqrt(v)**2!=v for v in (990**2-4*179685,179685))
for e in (849,216):
 assert probes(1697,e,3)=={'raw nonzero':4}
 assert probes(1697,e,756)=={'clean eqs':4}
 print('modulo 1697 host',e,': all rational and quintic slope-leader exceptions rejected by original rows',flush=True)

# Reconstruct the third scalar equation with only physical nonzero factors removed.
mrats=[mapk(f)for f in mm]
lden=C.constant(1)
for f in mrats:lden=(lden//lden.gcd(f.d))*f.d
assert saturated(lden,Rmap.d*Pmap.d)
mc=[f.n*(lden//f.d)for f in mrats]
h=mc[0]
for f in mc[1:]:h=h.gcd(f)
assert saturated(h,mapk(sym(F1)).n*mapk(sym(Hx)).n*S0*(S0-2)*(3*S0*S0-13*S0+16)*(N0p*z0-D0p))
mc=[f//h for f in mc]
ds=max(f.degrees()[0]for f in mc)
assert ds==6
def sub_grade(f):
 return sum((co(f,0,j)*(-jp0)**j*jp1**(ds-j)for j in range(f.degrees()[0]+1)),C.constant(0))
mc=list(map(sub_grade,mc))
gc=mc[0]
for f in mc[1:]:gc=gc.gcd(f)
assert saturated(gc,T0*S0*D0p*(S0-2))
marker_coefficients=[f//gc for f in mc]
assert [f.degrees()for f in marker_coefficients]==[(0,0,43 if j in (1,7)else 42,18)for j in range(13)]
print('the third scalar condition is the actual raw-pair marker, with degree at most (t:5, y:18, S:43)',flush=True)
