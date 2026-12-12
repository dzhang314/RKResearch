# Real ERK12 clean7, nonzero raw9: the unordered two-raw clock conic and zero tap.
from flint import fmpq_mpoly_ctx,fmpq
from math import prod,lcm,gcd
import json,time
C=fmpq_mpoly_ctx.get(('z','r','S','u'))
z0,r0,S0,u0=C.gens()
ow=time.monotonic()
class Rat:
 def __init__(self,n,d=1,rho=True):
  if not hasattr(n,'to_dict'):n=C.constant(n)
  if not hasattr(d,'to_dict'):d=C.constant(d)
  assert d!=0
  if rho and n!=0 and not (d.degrees()==(0,0,0,0) and n.leading_coefficient()==1):
   co=n.gcd(d)
   n,d=n//co,d//co
  l=d.leading_coefficient()
  self.n=n/l if n!=0 else C.constant(0)
  self.d=d/l if n!=0 else C.constant(1)
 @staticmethod
 def into(a):return a if isinstance(a,Rat)else Rat(a,rho=False)
 def __add__(a,b):
  b=Rat.into(b)
  if a.d==b.d:return Rat(a.n+b.n,a.d)
  c=a.d.gcd(b.d);u=a.d//c;s=b.d//c
  return Rat(a.n*s+b.n*u,a.d*s)
 __radd__=__add__
 def __neg__(a):return Rat(-a.n,a.d,rho=False)
 def __sub__(a,b):return a+-Rat.into(b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  b=Rat.into(b)
  if a.n==0 or b.n==0:return Rat(0,rho=False)
  g=a.n.gcd(b.d);h=b.n.gcd(a.d)
  return Rat((a.n//g)*(b.n//h),(a.d//h)*(b.d//g),rho=False)
 __rmul__=__mul__
 def __truediv__(a,b):
  b=Rat.into(b);return a*Rat(b.d,b.n,rho=False)
 def __rtruediv__(a,b):return Rat.into(b)/a
 def __pow__(a,n):
  return Rat(a.n**n,a.d**n,rho=False)if n>=0 else Rat(a.d**(-n),a.n**(-n),rho=False)
 def at(a,b):
  bb=Rat.into(b);assert bb.d==1
  return Rat(a.n.compose(bb.n,r0,S0,u0),a.d.compose(bb.n,r0,S0,u0))
z,r,S=[Rat(x,rho=False)for x in (z0,r0,S0)]
s0,s1,s2=map(Rat,(0,1,2))
def dp(a,b):return sum(x*y for x,y in zip(a,b))
q=fmpq
T=3*S*S-15*S+20
B=lambda x,v:[x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v]
g=lambda x,v:[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+(x*x+x-3)*v)/5]
X=[s1,s2,s2,S,S];V=[s1,Rat(-4),s0,S*S*(2-S),s0]
W=[s0,s0,Rat(q(-4,3)),S*S*(S-1)*(3*S-7)/3,-S**3*T/12]
mat=[list(a)+[Rat(int(i==j))for j in range(5)]for i,a in enumerate(zip(*(B(x,v)for x,v in zip(X,V))))]
for j in range(5):
 ix=next(k for k in range(j,5)if mat[k][j].n!=0)
 mat[ix],mat[j]=mat[j],mat[ix];de=mat[j][j];mat[j]=[x/de for x in mat[j]]
 for i in range(5):
  if j!=i:
   k=mat[i][j];mat[i]=[x-k*y for x,y in zip(mat[i],mat[j])]
Mi=[a[5:]for a in mat]
fit=lambda a:[dp(a,b)for b in zip(*Mi)]
UU=fit([(x-1)*v for x,v in zip(X,V)])
Wa=lambda x,v:dp(UU,g(x,v))
Ur=lambda x,v:(x-1)*v-dp(UU,B(x,v))
U=Ur(r,s0)
arr=[[x**5 for x in X],[x*x*v for x,v in zip(X,V)],W]
co=[fit(a)for a in arr];fs=[lambda x:x**6/6,lambda x:s0,lambda x:s0]
recz=lambda i,x,v:dp(co[i],g(x,v))-fs[i](x)
def line(i):
 a=(recz(i,s2,s0))/W[2];b=recz(i,S,s0)/W[4]
 return ((S-z)*a+(z-2)*b)/(S-2)
L=[line(i)for i in range(3)]
base=lambda i,x,v:recz(i,x,v)-L[i].at(x)*Wa(x,v)
Ds=[base(i,z,s0)for i in range(3)]
dcol=lambda v:[a-dp(co[i],B(r,v))-L[i]*U for i,a in enumerate((r**5,r*r*v,Wa(r,v)))]
Ea=dcol(s0);Gb=[a-b for a,b in zip(dcol(s1),Ea)]
assert (Gb[1]-(r-S)*(r-2)).n==0

u=Rat(u0,rho=False)
xs=[s1,s2,S,r]; vs=[s1,Rat(-4),V[3],u]
lg=[prod((z-b)/(a-b)for j,b in enumerate(xs)if i!=j)for i,a in enumerate(xs)]
zz=dp(lg,vs)
D=[base(i,z,zz)-zz*dp(lg,[base(i,x,v)/v for x,v in zip(xs,vs)])for i in range(3)]
E=dcol(u)
poly=[]
for i,j in [(0,1),(0,2),(1,2)]:
 a=(D[i]*E[j]-D[j]*E[i])/prod(z-b for b in xs)
 assert a.n.degrees()==(3,9,5,3) and a.d==(u0*(S0-2)*(3*S0*S0-15*S0+20)*(r0-1)**2)/3
 fac=a.n.factor()[1]
 assert len(fac)==1 and fac[0][1]==1
 a0=next(f for f,m in fac if f.degrees()[0]>0)
 poly.append(a0)

co=lambda f,j,k:C.from_dict({tuple(0 if a==j else b for a,b in enumerate(e)):v for e,v in f.to_dict().items()if e[j]==k})
P0,P1,P2=poly
Q1=P1+P0; Q2=P2-2*P0
A=co(Q2,3,2)*Q1-co(Q1,3,2)*Q2
J=A.numerator()if hasattr(A,'numerator')else A
q0=co(J,3,0);q1=co(J,3,1);d=q0.gcd(q1)
q0=q0//d;q1=q1//d

T0=3*S0*S0-15*S0+20
D0p=3*S0**3-15*S0*S0+24*S0-4
N0p=6*S0**3-26*S0*S0+36*S0
d0p=r0*D0p-N0p;J0p=N0p-D0p
mu0=9*S0**3-39*S0*S0+50*S0-12
F1=next(f for f,m in q0.factor()[1]if f.degrees()==(2,2,2,0))
Hx=next(f for f,m in q1.factor()[1]if f.degrees()==(2,2,4,0))
F2=next(f for f,m in P0.resultant(P1,'u').factor()[1]if f.degrees()==(2,2,8,0))
Egate=next(f for f,m in E[0].n.factor()[1]if f.degrees()[0]>0)
assert Q1.degrees()[3]==Q2.degrees()[3]==2
assert d==(S0-2)*T0*(z0-2)*(z0-S0)*r0*r0*(z0-r0)**2*(r0-1)**3/3
assert q0==-150*r0*r0*d0p*F1 and q1==-150*(S0-2)*Hx
assert Egate==5*(S0-2)**2*z0-T0*r0-S0*(3*S0*S0-11*S0+10)
def sym(q):
 G=lambda i,j:C.from_dict({(0,0,k,0):x for (a,b,k,u),x in q.to_dict().items()if (a,b)==(i,j)})
 aa=G(2,2)*r0*r0+G(2,1)*r0*z0+G(2,0)*(z0*z0-2*r0)+G(1,1)*r0+G(1,0)*z0+G(0,0)
 assert aa.compose(z0+r0,z0*r0,S0,u0)==q
 return aa
S2=sym(F2)
c0c=3*S0*S0-13*S0+18
assert S2==(
 (3*S0**6-36*S0**5+181*S0**4-452*S0**3+544*S0*S0-240*S0+48)*r0*r0
 -S0*D0p*(2*S0**3-9*S0*S0+10*S0+16)*z0*r0
 +2*S0*S0*D0p*(2*S0*S0-9*S0+14)*z0*z0
 -2*S0**3*c0c*(3*S0**3-11*S0*S0+6*S0+24)*z0
 +S0*S0*(9*S0**6-90*S0**5+377*S0**4-828*S0**3+1076*S0*S0-992*S0+704)*r0
 +4*S0**4*c0c*c0c)
assert F1==F1.compose(r0,z0,S0,u0) and Hx==Hx.compose(r0,z0,S0,u0)
def on_r_formula(a,n,d):
 h=a.degrees()[1]
 return sum((co(a,1,i)*n**i*d**(h-i)for i in range(h+1)),C.constant(0))
assert on_r_formula(Hx,N0p,D0p)==4*S0*(S0-1)*T0*J0p*(S0-2)**2*z0*z0
Pdouble=next(f for f,m in F1.resultant(Hx,'z').factor()[1]if f.degrees()==(0,2,7,0))
assert F1.resultant(Hx,'z')==-16*(S0-2)*S0*S0*(r0-2)**2*(r0-1)**2*(r0-S0)**2*Pdouble
B0=co(Pdouble,1,0);B1=co(Pdouble,1,1);B2=co(Pdouble,1,2)
assert B0.gcd(B1).gcd(B2).degrees()==(0,0,0,0)
assert sum((x*(-B1)**i*B0**j*B2**(2-i-j)*S0**k for (i,j,k,l),x in S2.to_dict().items()),C.constant(0))==0
print('zero amplitude leader: both raw clocks share an exact quadratic and satisfy the same symmetric conic',flush=True)
def usub(a):
 def ee(pol):
  h=pol.degrees()[3]
  return sum((co(pol,3,i)*(-q0)**i*q1**(h-i)for i in range(h+1)),C.constant(0)),h
 x,n=ee(a.n);y,m=ee(a.d)
 if n>m:y*=q1**(n-m)
 else:x*=q1**(m-n)
 return Rat(x,y)
F3s=[]
for f in poly:
 p=usub(Rat(f)).n
 f3=next(a for a,m in p.factor()[1]if a.degrees()==(3,3,8,0))
 bb=(r0-2)*(r0-S0)*F1*F2*f3*z0*z0*r0**3*(r0-1)**3
 q,rr=divmod(p,bb)
 assert rr==0 and q.degrees()==(0,0,0,0)
 F3s.append(f3)
proj=[F3s[i].resultant(F3s[j],'z')for i,j in [(0,1),(0,2),(1,2)]]
h=proj[0].gcd(proj[1]).gcd(proj[2])
pall=[f for f,m in h.factor()[1]if f.degrees()[1] in [2,4]]
assert [q.degrees() for q in pall]==[(0,2,4,0),(0,2,7,0),(0,4,8,0)] and pall[1]==Pdouble
known=S0**2*mu0**2*(r0-2)**2*(r0-S0)**2*d0p**2*r0**3*(S0-2)**4*prod(pall)
hs,hr=divmod(h,known);assert hr==0 and hs.degrees()==(0,0,0,0)
assert all((f//h).degrees()[0]==0 and (f//h).degrees()[1]==0 for f in proj)
def redp(a,p,v,i):
 n=p.degrees()[i];l=co(p,i,n)
 while a!=0 and a.degrees()[i]>=n:
  m=a.degrees()[i]
  a=l*a-co(a,i,m)*p*v**(m-n)
 return a
catalog=[]
for i,P in enumerate(pall):
 aa=[redp(a,P,r0,1)for a in F3s]
 restore=[]
 if P.degrees()==(0,4,8,0):
  common=[]
  for zr in (C.constant(0),C.constant(1),C.constant(2),S0,r0):
   if all(redp(a.compose(zr,r0,S0,u0),P,r0,1)==0 for a in aa):common.append(zr)
  assert common==[r0]
  for zr in common:aa=[redp(a//(z0-zr),P,r0,1)for a in aa]
 if P.degrees()==(0,2,7,0):
  # Vieta counterpart in the double-conic branch.
  L=co(P,1,2);K=co(P,1,1)+r0*L
  # exact pseudo quotient in z, integral after multiplying leading L.
  def pquo(a,p):
   q=C.constant(0);n=p.degrees()[0];l=co(p,0,n)
   while a!=0 and a.degrees()[0]>=n:
    m=a.degrees()[0];b=co(a,0,m)*z0**(m-n)
    a=l*a-b*p;q=l*q+b
   assert redp(a,P,r0,1)==0
   return redp(q,P,r0,1)
  aa=[pquo(a,z0*L+K)for a in aa]
 a,b,c=aa;ls=[]
 for F,G in [(a,b),(a,c),(b,c),(a,b+c),(a,b+2*c),(b,a+c),(b,a+2*c),(c,a+b),(c,a+2*b)]:
  if not F or not G:continue
  R=F.resultant(G,'z')
  q=R.resultant(P,'r')
  if q!=0:ls.append(q)
 if ls:
  xx=ls[0]
  for vv in ls[1:]:xx=xx.gcd(vv)
  Fs=[f for f,m in xx.factor()[1]]
  lead=co(P,1,P.degrees()[1])
  for f,m in lead.factor()[1]:
   if not any(f.gcd(a).degrees()[2]==f.degrees()[2] for a in Fs):Fs.append(f)
  catalog.append((P,Fs,aa))
 else:print('every mixed projection identically zero',flush=True)

from flint import fmpq_poly
from collections import Counter
HH=next(f for f,m in q1.factor()[1]if f.degrees()[0]>0)
FF=next(f for f,m in P0.resultant(P1,'u').factor()[1]if f.degrees()==(2,2,8,0))
GG=z0*(z0-1)*(z0-2)*(z0-S0)*(z0-r0)*HH*FF
d0=3*S0**3-15*S0*S0+24*S0-4;n0=6*S0**3-26*S0*S0+36*S0
RG=r0*(r0-1)*(r0-2)*(r0-S0)*(r0*d0-n0)
mu=9*S0**3-39*S0*S0+50*S0-12
SG=S0*(S0-1)*(S0-2)*(3*S0*S0-15*S0+20)*(3*S0*S0-13*S0+18)*(S0*S0-6*S0+10)
class Split(Exception):
 pass
def asqp(f):
 return fmpq_poly([f.to_dict().get((0,0,j,0),0)for j in range(f.degrees()[2]+1)])
def exact_chain(F,phi=None):
 p=asqp(F)
 zero=fmpq_poly();one=fmpq_poly([1]);n=F.degrees()[2]
 def K(a):return a%p
 def ki(a):
  g,u,v=a.xgcd(p);assert g.degree()==0 and g[0]!=0
  return (u/g[0])%p
 def trim(a):
  while a and a[-1]==0:a.pop()
  return a
 def add(a,b):
  A=list(a)+[zero]*max(0,len(b)-len(a));B=list(b)+[zero]*max(0,len(a)-len(b))
  return trim([x+y for x,y in zip(A,B)])
 def neg(a):return [-x for x in a]
 def sub(a,b):return add(a,neg(b))
 def kmul(a,b):return K(a*b)
 def vmul(a,b):
  if not a or not b:return []
  v=[zero]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   if x==0:continue
   for j,y in enumerate(b):
    if y!=0:v[i+j]+=x*y
  return trim([K(c)for c in v])
 def vdm(a,b):
  a=list(a);q=[zero]*max(0,len(a)-len(b)+1)
  if len(a)<len(b):return [],a
  k0=ki(b[-1])
  while len(a)>=len(b):
   d=len(a)-len(b);u=kmul(k0,a[-1]);q[d]=u
   for i,bi in enumerate(b):a[i+d]=K(a[i+d]-u*bi)
   trim(a)
  return trim(q),a
 def mon(a):
  if not a:return []
  v=ki(a[-1]);return [kmul(v,x)for x in a]
 def rgcd(a,b):
  while b:a,b=b,vdm(a,b)[1]
  return mon(a)
 def deriv(a):return trim([(i+1)*c for i,c in enumerate(a[1:])])
 def pack(X):
  pts={}
  for (z,r,s,u),a in X.to_dict().items():
   assert u==0
   pts.setdefault(z,{}).setdefault(r,{})[s]=a
  out=[]
  for j in range(X.degrees()[0]+1):
   rr=pts.get(j,{})
   poly=[]
   for k in range(max(rr,default=-1)+1):
    tt=rr.get(k,{})
    poly.append(K(fmpq_poly([tt.get(l,0)for l in range(max(tt,default=-1)+1)])))
   out.append(trim(poly))
  while out and not out[-1]:out.pop()
  return out
 def pack_r(X):
  a=pack(X)
  assert len(a)<=1
  return a[0]if a else []
 if phi is None:
  E0line=next(f for f,m in E[0].n.factor()[1]if f.degrees()[0]>0)
  zn=-co(E0line,0,0);zd=co(E0line,0,1)
  assert asqp(zd).gcd(p).degree()==0
  S10=15*S0**3-75*S0*S0+120*S0-52
  assert asqp(S10).gcd(p).degree()==0
  D00=usub(D[0]);D10=usub(D[1])
  zd0=z0*z0*(z0-1)*(z0-2)*(z0-S0)*(z0-r0)*FF
  for j,f in enumerate((D00,D10)):
   q,rem=divmod(f.n,zd0*(mu if j==0 else S10))
   assert rem==0 and q.degrees()==(0,0,0,0)
  def at_z(a):
   k=a.degrees()[0]
   return sum((co(a,0,j)*zn**j*zd**(k-j)for j in range(k+1)),C.constant(0))%F
  RR=[pack_r(at_z(f))for f in F3s]
  R=rgcd(rgcd(*RR[:2]),RR[2])
  if not R:return ('mu generic',)
  R,rem=vdm(R,rgcd(R,pack_r(at_z(GG))));assert not rem
 else:R=pack_r(phi)
 assert R
 R,rem=vdm(R,rgcd(R,deriv(R)));assert not rem
 R,rem=vdm(R,rgcd(R,pack_r(RG)));assert not rem
 if len(R)<2:return ('no r',)
 rows0=list(map(pack,F3s));guard0=pack(GG)
 def choose(R):
  R=mon(R)
  if len(R)<2:return ()
  def ez(a):return vdm(a,R)[1]
  def zi(a):
   aa,bb=R,a;x,y=[],[one]
   while bb:
    h,cc=vdm(aa,bb)
    aa,bb=bb,cc;x,y=y,sub(x,vmul(h,y))
   G=mon(aa)
   if len(G)>1:raise Split(G)
   return ez([kmul(ki(aa[0]),z)for z in x])
  def zg(a,b):
   while b:
    if len(b)==1:
     bi=zi(b[-1]);return [[one]]
    vi=zi(b[-1])
    while len(a)>=len(b):
     m=len(a)-len(b);u=ez(vmul(a[-1],vi))
     for i,v in enumerate(b):a[i+m]=ez(sub(a[i+m],vmul(u,v)))
     while a and not a[-1]:a.pop()
    a,b=b,a
   if a:
    ia=zi(a[-1]);a=[ez(vmul(x,ia))for x in a]
   return a
  def zzdm(a,b):
   a=list(a);ni=zi(b[-1]);q=[[]for _ in range(max(0,len(a)-len(b)+1))]
   while len(a)>=len(b):
    m=len(a)-len(b);u=ez(vmul(a[-1],ni));q[m]=u
    for i,v in enumerate(b):a[i+m]=ez(sub(a[i+m],vmul(u,v)))
    while a and not a[-1]:a.pop()
   while q and not q[-1]:q.pop()
   return q,a
  def vv(a,b):
   if not a or not b:return []
   w=[[]for _ in range(len(a)+len(b)-1)]
   for i,x in enumerate(a):
    for j,y in enumerate(b):w[i+j]=ez(add(w[i+j],vmul(x,y)))
   while w and not w[-1]:w.pop()
   return w
  def mapz(a):
   a=[ez(x)for x in a]
   while a and not a[-1]:a.pop()
   return a
  try:
   a,b,c=map(mapz,rows0)
   G=zg(zg(a,b),c)
   if len(G)==1:return ((len(R)-1,'no z'),)
   if not G:return ((len(R)-1,'all z'),)
   U=mapz(guard0);v=zzdm(U,G)[1];u=v
   for j in range(len(G)-2):u=zzdm(vv(u,v),G)[1]
   common=zg(G,u)
   return ((len(R)-1,'remaining z' if len(common)<len(G) else 'guard only',len(G)-1,len(common)-1),)
  except Split as e:
   L=e.args[0]
   M,rem=vdm(R,L);assert not rem and len(L)>1 and len(M)>1
   return choose(L)+choose(M)
 return choose(R)

assert exact_chain(mu)==('no r',)
scount=[]
for j,(P,Fs,rows) in enumerate(catalog):
 count=0
 for F in Fs:
  if SG%F==0 or F.gcd(mu).degrees()[2]==F.degrees()[2]:continue
  out=exact_chain(F,P)
  assert out==('no r',) or all(a[1]in ('guard only','no z')for a in out)
  count+=1
 scount.append(count)
print('nonconic recovered-amplitude branch excluded by exact characteristic-zero chains:',scount,flush=True)
zn=-co(Egate,0,0);zd=co(Egate,0,1)
at_z=lambda f:sum((co(f,0,j)*zn**j*zd**(f.degrees()[0]-j)for j in range(f.degrees()[0]+1)),C.constant(0))
af=[at_z(f) for f in [F2,usub(E[1]).n,usub(E[2]).n]]

basebad=r0*(r0-1)*(r0-2)*(r0-S0)*S0*(S0-2)*(3*S0*S0-15*S0+20)
sf=[]
for a in af:
 while (q:=a.gcd(basebad)).degrees()!= (0,0,0,0):a=a//q
 sf.append(a)
jj=[sf[i].resultant(sf[j],'r')for i,j in [(0,1),(0,2),(1,2)]]
gg=jj[0].gcd(jj[1]).gcd(jj[2])
from flint import fmpq_poly
F1g=next(f for f,m in q0.factor()[1]if f.degrees()[0]>0)
Hg=next(f for f,m in q1.factor()[1]if f.degrees()[0]>0)
RG2=at_z(F1g*Hg*z0*(z0-1)*(z0-2)*(z0-S0)*(z0-r0))*basebad
dgr=next(f for f,m in q0.factor()[1]if f.degrees()==(0,1,3,0))
RG2*=dgr
SG2=S0*(S0-1)*(S0-2)*(3*S0*S0-15*S0+20)*(3*S0*S0-14*S0+20)
def goodfp(a):
 return fmpq_poly([a.to_dict().get((0,0,j,0),0)for j in range(a.degrees()[2]+1)])
def finite(f):
 P=goodfp(f)
 def ki(a):
  g,u,_=a.xgcd(P);assert g.degree()==0 and g[0]!=0
  return (u/g[0])%P
 def tr(a):
  while a and a[-1]==0:a.pop()
  return a
 def vr(a,b):
  a=list(a);l=ki(b[-1])
  while len(a)>=len(b):
   j=len(a)-len(b);c=a[-1]*l%P
   for i,x in enumerate(b):a[j+i]=(a[j+i]-c*x)%P
   tr(a)
  return a
 def gcd_r(a,b):
  while b:a,b=b,vr(a,b)
  if not a:return []
  l=ki(a[-1]);return [c*l%P for c in a]
 def unpack(a):return tr([goodfp(co(a,1,j))%P for j in range(a.degrees()[1]+1)])
 pp=list(map(unpack,sf))
 k=gcd_r(gcd_r(*pp[:2]),pp[2])
 if len(k)<=1:return len(k)-1,len(k)-1
 guard=unpack(RG2)
 # All possible r roots are carried, including multiplicity.
 z=[fmpq_poly([1])]
 for j in range(len(k)-1):
  aux=[fmpq_poly()for i in range(len(z)+len(guard)-1)]
  for i,a in enumerate(z):
   for j,b in enumerate(guard):aux[i+j]=(aux[i+j]+a*b)%P
  z=vr(tr(aux),k)
  if not z:break
 return len(k)-1,len(gcd_r(k,z))-1

# No actual common zero of the added donor column on the nonzero-leader branch.
for f,m in gg.factor()[1]:
 if SG2%f==0:continue
 a,b=finite(f)
 assert a==b and a>=0
assert all(usub(c).n%F2==0 for c in D)
print('nonzero amplitude leader: full added column rank and zero eighth tap',flush=True)
Ss=lambda x:Rat(x,rho=False)
sr=-Ss(B1)/Ss(B2);pr=Ss(B0)/Ss(B2)
zero2=(s0,s0);one2=(s1,s0)
def e2(a):return a if isinstance(a,tuple) else (a if isinstance(a,Rat)else Rat(a),s0)
def add2(a,b):
 a=e2(a);b=e2(b);return a[0]+b[0],a[1]+b[1]
def neg2(a):return -a[0],-a[1]
def sub2(a,b):return add2(a,neg2(e2(b)))
def mul2(a,b):
 a=e2(a);b=e2(b);h=a[1]*b[1]
 return a[0]*b[0]-pr*h,a[0]*b[1]+a[1]*b[0]+sr*h
def inv2(a):
 a=e2(a);d=a[0]*a[0]+sr*a[0]*a[1]+pr*a[1]*a[1]
 return (a[0]+sr*a[1])/d,-a[1]/d
def eq2(a):return all(x.n==0 for x in a)
def pow2(a,n):
 v=one2
 while n:
  if n%2:v=mul2(v,a)
  n//=2
  if n:a=mul2(a,a)
 return v
r2=(s0,s1);z2=(sr,-s1)
rc=[pow2(r2,j)for j in range(15)];zc=[pow2(z2,j)for j in range(15)]
sp=[S**j for j in range(18)]
def ev2(a):
 v=zero2
 for (i,j,k,l),b in a.to_dict().items():
  assert l==0
  v=add2(v,mul2(mul2(rc[j],zc[i]),sp[k]*b))
 return v
assert eq2(ev2(F1)) and eq2(ev2(Hx)) and eq2(ev2(Pdouble))
pa=[[ev2(co(a,3,j))for j in range(a.degrees()[3]+1)]for a in [P0,Q1,Q2]]
def trim(a):
 while a and eq2(a[-1]):a.pop()
 return a
def gcd2(a,b):
 a,b=list(a),list(b)
 while b:
  v=inv2(b[-1])
  while len(a)>=len(b):
   w=mul2(v,a[-1]);dj=len(a)-len(b)
   for j,c in enumerate(b):a[dj+j]=sub2(a[dj+j],mul2(c,w))
   trim(a)
  a,b=b,a
 return [mul2(c,inv2(a[-1]))for c in a]
pa=list(map(trim,pa))
g0=gcd2(pa[0],pa[1]);g1=gcd2(g0,pa[2])
assert len(g1)==3 and eq2(g1[0]) and eq2(sub2(g1[2],one2))
assert all(len(p)==3 and all(eq2(sub2(y,mul2(p[2],x)))for x,y in zip(g1,p))for p in pa[1:])

norm=lambda a:a[0]**2+sr*a[0]*a[1]+pr*a[1]**2
def showfact(x):
 return [(f.degrees(),m)for f,m in x.n.factor()[1]],[(f.degrees(),m)for f,m in x.d.factor()[1]]
u2=neg2(g1[1]);uc=[pow2(u2,j)for j in range(6)]
def ev3(a):
 v=zero2
 for (i,j,k,l),b in a.to_dict().items():
  v=add2(v,mul2(mul2(mul2(rc[j],zc[i]),uc[l]),sp[k]*b))
 return v
def rat3(a):
 return mul2(ev3(a.n),inv2(ev3(a.d)))
E2=list(map(rat3,E));D2=list(map(rat3,D))
assert all(eq2(a)for a in D2)

const_forbidden=B2*(B1*B1-4*B0*B2)*B0*(B2+B1+B0)*(4*B2+2*B1+B0)*(S0*S0*B2+S0*B1+B0)*T0
def guarded(a):
 while True:
  q=a.gcd(const_forbidden)
  if q.degrees()==(0,0,0,0):return a.degrees()==(0,0,0,0)
  a=a//q
uc_den=g1[1][0].d*g1[1][1].d
lead_g=norm(pa[1][2]).n.gcd(norm(pa[2][2]).n)
normEg=norm(E2[0]).n.gcd(norm(E2[1]).n).gcd(norm(E2[2]).n)
assert guarded(uc_den) and guarded(lead_g) and guarded(normEg)
for e in (*E2,*D2,*pa[1],*pa[2]):
 assert all(guarded(c.d)for c in e)
print('zero amplitude leader: exact nonzero amplitude recovery, full rank and zero eighth tap',flush=True)
