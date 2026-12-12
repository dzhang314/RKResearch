# Nonmidpoint nonfixed raw tenth: one true characteristic-zero projection.
# The other integral projection is evaluated only in the selected residue field.
# Requires python-flint. Characteristic-zero arithmetic is performed before reduction.
from itertools import permutations
from math import prod
def actual_raw_then_clean11(p,eta,F,Z,t,S,r,z):
 iv=lambda a:pow(a%p,-1,p)
 x=Z.gen();u=F(0)
 Pp=[F(132),F(132*eta-330),F(132*eta**2-330*eta+300),F(132*eta**3-330*eta**2+300*eta-120),F(132*eta**4-330*eta**3+300*eta**2-120*eta+20)][::-1]
 P=lambda a:sum((v*a**i for i,v in enumerate(Pp)),u)
 FF=lambda a:a*(132*a**5-330*a**4+300*a**3-120*a*a+20*a-1)
 dot=lambda a,b:sum((x*y for x,y in zip(a,b)),u)
 B=lambda a,v:[a,a*a,a**3,v,a**4+iv(5)*(a-1)*v]
 rhs=lambda a,v:[iv(2)*(a*a-v),iv(3)*(a**3-v),iv(4)*(a**4+(a-2)*v),(1-a)*v,iv(5)*(a**5+(a*a+a-3)*v)]
 Tb=3*S*S-15*S+20
 Bb=-3*S*S+2*S*r+11*S-5*r-10
 Gb=(-9*S**3+21*S*S+8*S-20)*r+(6*S*S-18*S+8)*r*r+18*S**3-66*S*S+60*S
 Hv=-9*S**3*r*r+36*S**3*r-36*S**3+6*S*S*r**3+15*S*S*r*r-130*S*S*r+148*S*S-24*S*r**3+50*S*r*r+84*S*r-160*S+24*r**3-92*r*r+80*r
 if t==0 or S in (0,1,2) or r in (0,1,2,S) or z in (1,2,S,r) or P(2*t)==0 or Tb==0 or Bb==0 or Gb==0 or Hv==0:
  return "nonunit reconstruction guard"
 if FF(t*z)==0:return "fixed raw clock in residue"
 tau0=r*Gb/(12*S*(r-1)*Bb);V8=-r*r*Hv/Gb
 xx=list(map(F,[1,2,2]))+[S,S];vv=list(map(F,[1,-4,0]))+[S*S*(2-S),u]
 ww=[u,u,F(-4)*iv(3),S*S*(S-1)*(3*S-7)*iv(3),-S**3*Tb*iv(12)]
 paid=list(zip(*(B(a,b)for a,b in zip(xx,vv))))
 mat=[list(a)+[F(int(i==j))for j in range(5)]for i,a in enumerate(paid)]
 for j in range(5):
  pp=next(i for i in range(j,5)if mat[i][j]!=0)
  mat[j],mat[pp]=mat[pp],mat[j]
  d=mat[j][j];mat[j]=[a/d for a in mat[j]]
  for i in range(5):
   if i!=j:
    d=mat[i][j];mat[i]=[a-d*b for a,b in zip(mat[i],mat[j])]
 Mi=[a[5:]for a in mat]
 cf=lambda a:[dot(a,b)for b in zip(*Mi)]
 drive=[(a-1)*b for a,b in zip(xx,vv)]; vv0=cf(drive)
 w0=lambda a,v:dot(vv0,rhs(a,v))
 W8=w0(r,V8);dU=(r-1)*V8-dot(vv0,B(r,V8));W9=w0(r,u)+tau0*dU
 assert dU==-5*r*(r-1)*(r-2)*(r-S)
 Wm=lambda a:-F(2)*iv(3)*a*P(t*a)/P(2*t)
 assert W9==Wm(r)
 marks=[F(1),F(2),S,r];rawval=[F(1),F(-4),vv[3],V8];rawW=[u,u,ww[3],W8]
 Lg=lambda a:sum((v*prod((x-b)/(a-b)for b in marks if a!=b)for a,v in zip(marks,a)),Z([]))
 V=Lg(rawval);vz=V(z)
 if vz==0:return "raw value vanishes in residue"
 theta=F(eta)/t;nu=-F(3)*iv(2)*t*t*P(2*t)
 M=Lg([(FF(t*a)-nu*(a-theta)*b)/v for a,v,b in zip(marks,rawval,rawW)])
 ind=[[a**5 for a in xx],[a*a*b for a,b in zip(xx,vv)],ww]
 cb=[cf(row)for row in ind]
 sc=lambda i,a:iv(6)*a**6 if i==0 else u
 LL=[];HH=[]
 for i,f in enumerate(cb):
  l2=(dot(f,rhs(F(2),u))-sc(i,F(2)))/ww[2]
  lS=(dot(f,rhs(S,u))-sc(i,S))/ww[4]
  l=((S-x)*l2+(x-2)*lS)/(S-2)
  LL.append(l)
  HH.append(Lg([(dot(f,rhs(a,v))-sc(i,a)-l(a)*w)/v for a,v,w in zip(marks,rawval,rawW)]))
 xx=xx+[r,r];vv=vv+[V8,u];ww=ww+[W8,W9]
 def f6(a,b,v,w,E,poly=False):
  la=[l if poly else l(E)for l in LL];H=[h if poly else h(E)for h in HH]
  drv=[(a0-1)*b0 for a0,b0 in zip(a,b)]
  ii=[[a0**5 for a0 in a],[a0*a0*b0 for a0,b0 in zip(a,b)],w]
  R=[list(row)+[rt]for row,rt in zip(zip(*(B(a0,b0)for a0,b0 in zip(a,b))),rhs(E,v))]
  for i,(f,l,y)in enumerate(zip(ii,la,H)):
   R.append([f0-l*d for f0,d in zip(f,drv)]+[sc(i,E)+v*y])
  MM=M if poly else M(E)
  R.append([nu*(E-theta)*w for w in drv]+[FF(t*E)-v*MM])
  return R
 M10=f6(xx,vv,vz,ww,z)
 for k in range(7):
  pp=next((i for i in range(k,9)if M10[i][k]!=0),None)
  if pp is None:return "raw10 residue rank deficient"
  M10[k],M10[pp]=M10[pp],M10[k];d=M10[k][k];M10[k]=[a/d for a in M10[k]]
  for i in range(9):
   if i!=k:
    d=M10[i][k];M10[i]=[a-d*b for a,b in zip(M10[i],M10[k])]
 if any(row[-1]!=0 for row in M10[7:]):return "raw10 original rank exclusion"
 N10=[row[-1]for row in M10[:7]]
 W10=dot(N10,[(a-1)*v for a,v in zip(xx,vv)])
 assert FF(t*z)==vz*M(z)+nu*(z-theta)*W10
 # Recover the original early clean Cauchy quadratic without assuming any weights nonzero.
 PR=F(1-eta); Fr=FF(1-x); F0=Fr//(x-PR);assert Fr%(x-PR)==0
 L=sum((Fr[i]*sum((x**(i-j-1)*iv(j+1)for j in range(i)),Z([]))for i in range(1,7)),Z([]))-(Fr-1)//x*iv(42)
 E4=(x-1)*(x-1+2*t)*(x-1+S*t)*(x-1+r*t)
 A0=x*x*(x-PR)*L*E4%F0;A1=x*A0%F0;A2=x*A1%F0
 D0=A0[3]*A1[4]-A0[4]*A1[3]
 if D0==0:return "Cauchy residue determinant zero"
 A=(A0[3]*A2[4]-A0[4]*A2[3])/D0;B0=(A1[3]*A2[4]-A1[4]*A2[3])/D0
 H=((1-t*x)**2-A*(1-t*x)+B0)/(t*t)
 xx.append(z); vv.append(vz);ww.append(W10)
 mat=f6(xx,vv,Z([]),ww,x,True)
 M11=[[Z([a])if a.__class__==u.__class__ else a for a in row]for row in mat]
 for j in range(5):
  k=next(i for i in range(j,5)if M11[i][j]!=0)
  M11[j],M11[k]=M11[k],M11[j];d=M11[j][j][0]
  for i in range(j+1,9):
   lam=M11[i][j]/d; M11[i]=[a-lam*b for a,b in zip(M11[i],M11[j])]
 reduced=[row[5:]for row in M11[5:]]
 d0=Z([])
 for jj in permutations(range(4)):
  sg=(-1)**sum(a>b for i,a in enumerate(jj)for b in jj[i+1:])
  d0+=sg*prod(reduced[i][j]for i,j in enumerate(jj))
 g=H.gcd(d0)
 if g.degree()==0:return "clean11 original compatibility exclusion"
 return ("clean11 remaining gcd",g.degree())

from flint import fmpq_mpoly_ctx,fmpq
from math import prod,lcm,gcd
import json,time
C=fmpq_mpoly_ctx.get(('z','r','S'))
z0,r0,S0=C.gens()
ow=time.monotonic()
class Rat:
 def __init__(self,n,d=1,rho=True):
  if not hasattr(n,'to_dict'):n=C.constant(n)
  if not hasattr(d,'to_dict'):d=C.constant(d)
  assert d!=0
  if rho and n!=0 and not (d.degrees()==(0,0,0) and n.leading_coefficient()==1):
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
  return Rat(a.n.compose(bb.n,r0,S0),a.d.compose(bb.n,r0,S0))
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
tau=-Ds[0].at(r)/Ea[0].at(r);V8=(-Ds[1].at(r)/tau-Ea[1].at(r))/Gb[1]
Delta=tau*U; W8=Wa(r,V8)
E=[*Ea[:2],Ea[2]+Delta]; Gp=[*Gb[:2],Gb[2]-Delta/V8]
zv=[s1,s2,S,r];vv=[s1,Rat(-4),V[3],V8];ww=[s0,s0,W[3],W8]
lgs=[prod((z-b)/(a-b)for j,b in enumerate(zv)if i!=j)for i,a in enumerate(zv)]
Vz=dp(lgs,vv)
Dv=[base(i,z,Vz)-Vz*dp(lgs,[base(i,x,v)/v for x,v in zip(zv,vv)])for i in range(3)]
ds=[Dv[0],Dv[2]*Gp[1]-Dv[1]*Gp[2]]
es=[E[0],E[2]*Gp[1]-E[1]*Gp[2]]
M01=(ds[0]*es[1]-ds[1]*es[0])/prod(z-a for a in zv)
Sstar=-3*S*S+2*S*r+11*S-5*r-10
Zr=r*(r-2)*(2*r-5)-S*(3*r*r-15*r+20)
pv=[s0,s1,S*S*T/8,r*r*T*Zr/(8*S*Sstar)]
ca=[(a*b+q(3,2)*w)/v for a,b,w,v in zip(zv,pv,ww,vv)]
def primitive(xs):
 d=C.constant(1)
 for a in xs:d=(d//d.gcd(a.d))*a.d
 ls=[(d//a.d)*a.n for a in xs]
 common=ls[0]
 for a in ls[1:]:common=common.gcd(a)
 ex=[p//common for p in ls]
 aco=[int(v.denominator) for e in ex for v in e.to_dict().values()]
 dnm=lcm(*aco)
 return [[(tuple(map(int,e)),int(v*dnm))for e,v in p.to_dict().items()]for p in ex],Rat(common,d*dnm)
# Keep the primitive z-dependent factor, with exact pure parameter factorization.
fac=M01.n.factor()[1]
pp=[a for a,m in fac if a.degrees()[0]>0]
assert len(pp)==1 and pp[0].degrees()[0]==3
d0=lcm(*(int(v.denominator)for v in pp[0].to_dict().values()))
m0=[(tuple(map(int,e)),int(v*d0))for e,v in pp[0].to_dict().items()]

raw_data=[m0]

host0,hostscale=primitive([lgs[0],sum(a*b*l for a,b,l in zip(zv[1:],ca[1:],lgs[1:])),sum(b*l for b,l in zip(ca[1:],lgs[1:]))])
Gamma=(-9*S**3+21*S*S+8*S-20)*r+(6*S*S-18*S+8)*r*r+18*S**3-66*S*S+60*S
Hv=-9*S**3*r*r+36*S**3*r-36*S**3+6*S*S*r**3+15*S*S*r*r-130*S*S*r+148*S*S-24*S*r**3+50*S*r*r+84*S*r-160*S+24*r**3-92*r*r+80*r
assert (tau-r*Gamma/(12*S*(r-1)*Sstar)).n==0
assert (V8+r*r*Hv/Gamma).n==0
assert (U+5*r*(r-1)*(r-2)*(r-S)).n==0
prior=M01/Rat(pp[0])*S*(S-2)*T*Sstar*Gamma*Hv**2/(r*(r-2)*(r-1)*(r-S)**2)
marker0=hostscale*S*(S-1)*(r-1)*Sstar*Hv
assert prior.n.degrees()==prior.d.degrees()==marker0.n.degrees()==marker0.d.degrees()==(0,0,0)
assert prior.n!=0 and marker0.n!=0

mt=q(3,2)*z*Wa(z,Vz)-Vz*sum(a*b*l for a,b,l in zip(zv[1:],ca[1:],lgs[1:]))
me=-q(3,2)*Wa(z,Vz)+Vz*dp(ca[1:],lgs[1:])
d,e=ds[0],es[0]
raw_coeff,raw_scale=primitive([q(3,2)*z*U*d-e*mt,-q(3,2)*U*d-e*me,e*Vz*lgs[0],-z*e])
g0=raw_scale*S*(S-2)*(S-1)*T*Sstar*Gamma*Hv/(r*(r-S))
assert g0.n.degrees()==g0.d.degrees()==(0,0,0) and g0.n!=0
print('actual raw determinant, first undivided marker minor and their guards: exact')

d,e=ds[1],es[1]
raw_coeff_1,raw_scale_1=primitive([q(3,2)*z*U*d-e*mt,-q(3,2)*U*d-e*me,e*Vz*lgs[0],-z*e])
g1=raw_scale_1*S**2*(S-2)*(S-1)*T*Sstar**2*Gamma*Hv**2/(r*(r-2)*(r-S)**2)
assert g1.n.degrees()==g1.d.degrees()==(0,0,0) and g1.n!=0

V0numRat=3*r*r*S*S-4*r*r*S-8*r*r-9*r*S**3+29*r*S*S-28*r*S+20*r+18*S**3-66*S*S+60*S
vscale=Vz.at(0)*(S-2)*(r-2)*Gamma/(S*r*V0numRat)
assert vscale.n.degrees()==vscale.d.degrees()==(0,0,0) and vscale.n!=0
# Non-midpoint shared-affine raw tenth: characteristic-zero quartic projection.
from flint import fmpz_mpoly_ctx,fmpz_poly,fmpq_poly
from time import monotonic
CZ=fmpz_mpoly_ctx.get(('alpha','z','r','S','t'))
al,z,r,S,t=CZ.gens(); E=al**4-990*al**2+179685
nil=CZ.constant(0); one=CZ.constant(1)
red=lambda a:a%E
assert E.degrees()==(4,0,0,0,0)
def muli(*a):
 v=a[0]
 for b in a[1:]:v=red(v*b)
 return v
def D(a,b):
 q,e=divmod(a,b);assert red(e)==0
 return red(q)
co=[-1,20,-120,300,-330,132]
epa=[CZ.constant(66**4)]
for j in range(1,5):epa.append(red((al+33)**j)*66**(4-j))
P=lambda X:red(sum((a*sum((X**(i-1-j)*epa[j]for j in range(i)),nil)for i,a in enumerate(co)if i),nil))
T=lambda X:3*X*X-15*X+20
B=lambda X:-3*S*S+2*S*X+11*S-5*X-10
P2=P(2*t)
K=D(8*P(t*S)-S*S*T(S)*P2,S-2)
Z0=r*(r-2)*(2*r-5)-S*T(r)
R=D(D(8*S*B(r)*P(t*r)-r*r*T(S)*Z0*P2,r-2)-S*B(S)*K,r-S)
v=lambda a:CZ.from_dict({(0,i,j,k,0):d for (i,j,k),d in a})
G=v(m0); mn=[]
CF4=fmpq_mpoly_ctx.get(('alpha','z','r','S','t'))
qf=lambda a:CF4.from_dict({e:int(y)for e,y in a.to_dict().items()})
al_q,z_q,r_q,S_q,t_q=CF4.gens()
Eq=qf(E)
qtcoeff=lambda f,k:CF4.from_dict({(*e[:4],0):a for e,a in f.to_dict().items()if e[4]==k})
def divides_over_Q(a,b):
 a,b=qf(a),qf(b)
 n=b.degrees()[4];lead=qtcoeff(b,n)
 assert lead.degrees()[0]==0
 while a!=0 and a.degrees()[4]>=n:
  d=a.degrees()[4]
  q,rem=divmod(qtcoeff(a,d),lead);assert rem==0
  a=(a-q*b*t_q**(d-n))%Eq
 assert a==0
for abc in (raw_coeff,raw_coeff_1):
 a,b,c,d=map(v,abc)
 raw=red((66*t*a+(al+33)*b)*P2+(66*t-al-33)*c*P(t)+(66*t*z-al-33)*d*P(t*z))
 assert raw%(z-1)==0 and raw%(z-2)==0
 divides_over_Q(raw%(z-S),K)
 divides_over_Q(raw%(z-r),S*B(S)*K+(r-S)*R)
 mn.append(raw//((z-1)*(z-2)*(z-S)*(z-r)))
AtS1=lambda a:a.compose(al,z,r,CZ.constant(1),t)
Atr1=lambda a:a.compose(al,z,CZ.constant(1),S,t)
for a in mn:
 divides_over_Q(AtS1(a),AtS1(K))
 divides_over_Q(Atr1(a),Atr1(S*B(S)*K+(r-S)*R))
print('exact S=1 and r=1 marker identities in the nonmidpoint coefficient field',flush=True)
from math import isqrt
assert all(isqrt(a)**2!=a for a in (990**2-4*179685,179685))
etaq=(al_q+33)/66
assert (sum((c*etaq**i for i,c in enumerate(co)),0))%Eq==0
def primitive_int(a):
 content=gcd(*(int(v)for v in a.to_dict().values()))
 assert content!=0 and content%1697!=0
 return a//content
K,R,P2,*mn=map(primitive_int,(K,R,P2,*mn))
Gamma=(-9*S**3+21*S*S+8*S-20)*r+(6*S*S-18*S+8)*r*r+18*S**3-66*S*S+60*S
Hv=-9*S**3*r*r+36*S**3*r-36*S**3+6*S*S*r**3+15*S*S*r*r-130*S*S*r+148*S*S-24*S*r**3+50*S*r*r+84*S*r-160*S+24*r**3-92*r*r+80*r
Gu=(r-2)**2*S*(S-2)**2*Gamma**2*Hv**3
cf=lambda f,i,k:CZ.from_dict({tuple(0 if j==i else a for j,a in enumerate(e)):v for e,v in f.to_dict().items()if e[i]==k})
def coeffs(f,w):
 out=[{} for _ in range(f.degrees()[w]+1)]
 for e,a in f.to_dict().items():
  k=e[w];out[k][e[:w]+(0,)+e[w+1:]]=a
 return [CZ.from_dict(d)for d in out]
def hor(f,A,j,x):
 c0,c1,c2,L=coeffs(f,j)
 a=coeffs(A,j); n=len(a)-1
 assert n>=2
 u,v,w=a[n-2:]
 p=one
 for j in range(n-3,-1,-1):
  p=muli(p,L)
  u,v,w=muli(p,a[j])-muli(c0,w),muli(L,u)-muli(c1,w),muli(L,v)-muli(c2,w)
 return u+x*v+x*x*w,n-2,L
def norm33(f,g,j):
 a=coeffs(f,j);b=coeffs(g,j)
 assert len(a)==len(b)==4
 d=lambda i,j:muli(a[i],b[j])-muli(a[j],b[i])
 c,u,v,w,x,y=d(1,0),d(2,0),d(3,0),d(2,1)+d(3,0),d(3,1),d(3,2)
 return -muli(c,muli(w,y)-muli(x,x))+muli(u,muli(u,y)-muli(v,x))-muli(v,muli(u,x)-muli(v,w))
def norm32(f,g,j):
 d,c,b,a=coeffs(f,j); w,v,u=coeffs(g,j)
 u2,v2,w2=muli(u,u),muli(v,v),muli(w,w)
 ac,ad,bd,cd=muli(a,c),muli(a,d),muli(b,d),muli(c,d)
 return muli(muli(a,a,w)-muli(a,b,v)-2*muli(ac,u)+muli(b,b,u),w2)+muli(muli(ac,v2)+muli(3*ad-muli(b,c),u,v)+muli(muli(c,c)-2*bd,u2),w)+muli(muli(bd,u)-muli(ad,v),v2)+muli(muli(d,d,u)-muli(cd,v),u2)
def pack(f,T=fmpz_poly):
 out=[{} for _ in range(4)]
 for e,v in f.to_dict().items():
  assert all(e[j]==0 for j in (1,2,3)) and e[0]<4
  out[e[0]][e[4]]=int(v)
 return tuple(T([a.get(j,0)for j in range(max(a,default=-1)+1)])for a in out)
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
def qn32(a,b,c,d,u,v,w):
 u2,v2,w2=qm(u,u),qm(v,v),qm(w,w)
 ac,ad,bd,cd=qm(a,c),qm(a,d),qm(b,d),qm(c,d)
 f=qadd(qsub(qsub(qm(a,a,w),qm(a,b,v)),qscale(2,qm(ac,u))),qm(b,b,u))
 g=qadd(qadd(qm(ac,v2),qm(qsub(qscale(3,ad),qm(b,c)),u,v)),qm(qsub(qm(c,c),qscale(2,bd)),u2))
 h=qsub(qm(bd,u),qm(ad,v))
 i=qsub(qm(d,d,u),qm(cd,v))
 return qadd(qadd(qm(f,w2),qm(g,w)),qadd(qm(h,v2),qm(i,u2)))
def qdeg(a):return max(x.degree() for x in a)
def qtr(a,n):return tuple(type(p)(p.coeffs()[:n])for p in a)
def qrv(a,n):return tuple(type(p)([p[n-i]for i in range(n+1)])for p in a)
def powQ(a,n):
 T=type(a[0]); b=tuple(T([int(i==0)])for i in range(4))
 while n:
  if n&1:b=qm(a,b)
  n//=2
  if n:a=qm(a,a)
 return b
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
def di(k,v):
 # Exact integer quotient, in reversed coefficient order, with divide-and-
 # conquer triangular solves. No large rational inverse series is formed.
 n=qdeg(k);m=qdeg(v);size=n-m+1;assert size>=1
 ct=gcd(*(int(f.content())for f in v))
 assert ct!=0 and all(int(f.content())%ct==0 for f in k)
 if ct!=1:
  k=tuple(p//ct for p in k);v=tuple(p//ct for p in v)
 rk,rv=qrv(k,n),qrv(v,m)
 ep=fmpq_poly([179685,0,-990,0,1])
 lead=fmpq_poly([a[0]for a in rv]);g,u,_=lead.xgcd(ep);assert g.degree()==0
 b=(u/g[0])%ep
 M=lcm(*(int(b[j].denominator)for j in range(4)))
 Inv=tuple(fmpz_poly([int(M*b[j])])for j in range(4))
 def solve(a,d):
  if d==1:
   c=qm(qtr(a,1),Inv)
   assert all(y[0]%M==0 for y in c)
   return tuple(fmpz_poly([y[0]//M])for y in c)
  h=d//2
  x=solve(qtr(a,h),h)
  rr=qsub(a,qtr(qm(qtr(rv,d),x),d))
  assert all(y.truncate(h)==0 for y in rr)
  y=solve(tuple(p.right_shift(h)for p in rr),d-h)
  return qadd(x,tuple(p.left_shift(h)for p in y))
 quotient=qrv(solve(qtr(rk,size),size),size-1)
 assert qm(quotient,v)==k
 return quotient
Ls=cf(K,3,3);Lr=cf(R,2,3)
NR=pack(norm32(K,Lr,3))
ct=[pack(a)for a in coeffs(K,3)]
assert qdeg(NR)==20 and qdeg(ct[3])==4
assert Lr.compose(al,z,r,CZ.constant(0),t)!=0
# Work in the degree-three S-quotient throughout the r-projection.  This
# avoids materializing either very large characteristic-zero bivariate norm.
Q0=tuple(fmpz_poly()for _ in range(4))
Q1=tuple(fmpz_poly([int(j==0)])for j in range(4))
L=ct[3];k0=qm(ct[0],L,L);k1=qm(ct[1],L);k2=ct[2]
X0=(Q0,Q0,Q0);X1=(Q1,Q0,Q0)
def Xadd(a,b):return tuple(qadd(x,y)for x,y in zip(a,b))
def Xsub(a,b):return tuple(qsub(x,y)for x,y in zip(a,b))
def Xscale(n,a):return tuple(qscale(n,x)for x in a)
def Xtap(a,q):return tuple(qm(x,q)for x in a)
def Xx(a):
 u,v,w=a
 return qscale(-1,qm(k0,w)),qsub(u,qm(k1,w)),qsub(v,qm(k2,w))
def Xmul(a,b):
 u,v,w=a;p,q,r=b
 ur=qm(u,p);vs=qm(v,q);wt=qm(w,r)
 c1=qsub(qsub(qm(qadd(u,v),qadd(p,q)),ur),vs)
 c3=qsub(qsub(qm(qadd(v,w),qadd(q,r)),vs),wt)
 c2=qadd(vs,qsub(qsub(qm(qadd(u,w),qadd(p,r)),ur),wt))
 c3=qsub(c3,qm(k2,wt))
 return qsub(ur,qm(k0,c3)),qsub(qsub(c1,qm(k0,wt)),qm(k1,c3)),qsub(qsub(c2,qm(k1,wt)),qm(k2,c3))
def Xp(*a):
 x=a[0]
 for b in a[1:]:x=Xmul(x,b)
 return x
def Xn32(a,b,c,d,u,v,w):
 u2,v2,w2=Xp(u,u),Xp(v,v),Xp(w,w)
 ac,ad,bd,cd=Xp(a,c),Xp(a,d),Xp(b,d),Xp(c,d)
 f=Xadd(Xsub(Xsub(Xp(a,a,w),Xp(a,b,v)),Xscale(2,Xp(ac,u))),Xp(b,b,u))
 g=Xadd(Xadd(Xp(ac,v2),Xp(Xsub(Xscale(3,ad),Xp(b,c)),u,v)),Xp(Xsub(Xp(c,c),Xscale(2,bd)),u2))
 h=Xsub(Xp(bd,u),Xp(ad,v))
 i=Xsub(Xp(d,d,u),Xp(cd,v))
 return Xadd(Xadd(Xp(f,w2),Xp(g,w)),Xadd(Xp(h,v2),Xp(i,u2)))
def Xnorm(a):
 # determinant of multiplication by a in the monic quotient
 b=Xx(a);c=Xx(b)
 co=lambda i,j:qsub(qm(b[i],c[j]),qm(b[j],c[i]))
 return qadd(qsub(qm(a[0],co(1,2)),qm(a[1],co(0,2))),qm(a[2],co(0,1)))
xc=[X1];ll=[Q1]
def xbases(d):
 while len(xc)<=d:
  xc.append(Xx(xc[-1]));ll.append(qm(ll[-1],L))
 return [Xtap(xc[i],ll[d-i])for i in range(d+1)]
def xpoly(f,basis):
 x=X0
 for c,B in zip(coeffs(f,3),basis):
  if c!=0:x=Xadd(x,Xtap(B,pack(c)))
 return x
rdegS=R.degrees()[3];leadS=Lr.degrees()[3]
Rcoeff=[xpoly(a,xbases(rdegS))for a in coeffs(R,2)]
assert Xnorm(Rcoeff[3])==qm(powQ(L,3*rdegS-leadS),NR)
assert K.compose(al,z,r,CZ.constant(0),t).degrees()[4]==0
Ast=[]; Js=[]; Pads=[]
for i,g in enumerate(mn):
 A=D(norm33(G,g,1),Gu)
 Ast.append(A)
 if i:continue
 print('exact first receiver projection in the quartic field',A.degrees(),flush=True)
 adegS=A.degrees()[3];ab=xbases(adegS)
 a=[xpoly(a,ab)for a in coeffs(A,2)];n=len(a)-1
 u,v,w=a[-3:];c0,c1,c2,lr=Rcoeff;p=X1
 for j in range(n-3,-1,-1):
  p=Xp(p,lr)
  u,v,w=Xsub(Xp(p,a[j]),Xp(c0,w)),Xsub(Xp(lr,u),Xp(c1,w)),Xsub(Xp(lr,v),Xp(c2,w))
 assert any(qdeg(x)>=0 for x in w)
 e=2+3*(n-2)-n
 print('quartic r pseudo in the cubic S quotient',i,e,flush=True)
 b=Xn32(*Rcoeff[::-1],w,v,u)
 numerator=Xnorm(b)
 print('quartic scaled S norm degree',i,qdeg(numerator),flush=True)
 Ddeg=n*rdegS+3*adegS
 den=qm(powQ(L,(3*rdegS-leadS)*e+2*Ddeg),powQ(NR,e))
 j=di(numerator,qm(den,powQ(L,75)))
 assert qdeg(j)==1898
 Js.append(j)
 print('first exact scale projection degree 1898 after the verified leading multipliers',flush=True)

def small_norm_K(a):
 n=a.degrees()[3]
 if n<=1:return pack(red(K.resultant(a,'S')))
 if n==2:return pack(norm32(K,a,3))
 if n==3:return pack(norm33(K,a,3))
 p,i,_=hor(K,a,3,S)
 assert p.degrees()[3]==2
 return dq(pack(norm32(K,p,3)),powQ(ct[3],2+3*i-n))
def inv4(a):
 f=fmpq_poly([p[0]for p in a]); E=fmpq_poly([179685,0,-990,0,1])
 g,u,v=f.xgcd(E);assert g.degree()==0
 q=(u/g[0])%E
 return tuple(fmpq_poly([q[i]])for i in range(4))
def qmon(a):
 d=qdeg(a);return qm(frac(a),inv4(tuple(fmpq_poly([p[d]])for p in a)))
qx=tuple(fmpz_poly([0,int(i==0)])for i in range(4))
lum=qmon(ct[3]); lrm=qmon(dq(NR,ct[3])); p2m=qmon(pack(P2))
sone=qmon(dq(pack(AtS1(K)),qx))
ds2=qmon(small_norm_K(S-2)); ds5=qmon(small_norm_K(3*S-5))
dsx=qmon(small_norm_K((S-3)*(9*S*S-46*S+60))); ds=qm(ds2,ds5,dsx)
dold=qmon(dq(small_norm_K(Atr1(R)),qm(qx,powQ(lum,3))))
V0num=3*r*r*S*S-4*r*r*S-8*r*r-9*r*S**3+29*r*S*S-28*r*S+20*r+18*S**3-66*S*S+60*S
makecoef=lambda a:CZ.from_dict({(0,i,j,k,0):d for (i,j,k),d in a})
for a in (G,*map(makecoef,raw_coeff),*map(makecoef,raw_coeff_1)):
 D(cf(a,1,0),V0num)
# V(0) component only: its exact scalar ratio was verified in the same
# rational, host-independent paid frame.
v0m=qmon(dq(small_norm_K(norm32(R,V0num,2)),qm(powQ(lum,4),ds)))
facts=[lum,lrm,p2m,sone,ds2,ds5,dsx,dold,v0m,frac(qx)]
assert [qdeg(f)for f in facts]==[4,16,4,3,4,4,12,19,40,1]
art=qm(*(powQ(f,k)for f,k in zip(facts,[112,7,12,9,21,18,16,3,1,30])))
assert qdeg(art)==1110
Jred=[dq(j,art)for j in Js]
assert [qdeg(j)for j in Jred]==[788]
print('first exact degree-1110 artifact division, with degree-788 residual',flush=True)

GS=(S_q-2)*(S_q-3)*(3*S_q-5)*(9*S_q*S_q-46*S_q+60)
rb=lambda f:(f%GS)%Eq
def isg(f):
 a=fmpq_poly([f.to_dict().get((0,0,0,j,0),0)for j in range(f.degrees()[3]+1)])
 b=fmpq_poly([GS.to_dict().get((0,0,0,j,0),0)for j in range(GS.degrees()[3]+1)])
 g,u,_=a.xgcd(b);assert g.degree()==0 and g[0]!=0
 return CF4.from_dict({(0,0,0,j,0):c for j,c in enumerate((u/g[0]).coeffs())if c!=0})
rr=rb((3*S_q-5)*(S_q-2)*isg(2*S_q-5))
for a in (B(r),Gamma,G,*map(makecoef,raw_coeff),*map(makecoef,raw_coeff_1)):
 assert rb(qf(a).compose(al_q,z_q,rr,S_q,t_q))==0
w=rb(qf(R).compose(al_q,z_q,rr,S_q,t_q))
k=qf(K);ik=isg(qtcoeff(k,4))
while w!=0 and w.degrees()[4]>=4:
 j=w.degrees()[4]
 w=rb(w-rb(qtcoeff(w,j)*ik)*t_q**(j-4)*k)
assert w==0
print('exact quartic singular prefix for both marker minors',flush=True)
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx
def prove_residue(p,eta):
 C=fmpz_mod_mpoly_ctx.get(('h','z','r','S','t'),modulus=p)
 h,z,r,S,t=C.gens(); one=C.constant(1); nil=C.constant(0)
 cc=lambda v:C.constant(v%p)
 iv=lambda v:pow(v%p,-1,p)
 Fp=fmpz_mod_poly_ctx(p)
 g5=Fp([-1,20,-120,300,-330,132]); pp,rem=divmod(g5,Fp([-eta,1])); assert rem==0
 P=lambda X:sum((int(a)*X**i for i,a in enumerate(pp.coeffs())),nil)
 T=lambda X:3*X*X-15*X+20
 B=lambda X:-3*S*S+2*S*X+11*S-5*X-10
 F=lambda X:X*(132*X**5-330*X**4+300*X**3-120*X*X+20*X-1)
 exact=lambda f,g:divmod(f,g)[0] if divmod(f,g)[1]==0 else (_ for _ in ()).throw(AssertionError())
 K=exact(8*P(t*S)-S*S*T(S)*P(2*t),S-2)
 Z0=r*(r-2)*(2*r-5)-S*T(r)
 RR=8*S*B(r)*P(t*r)-r*r*T(S)*Z0*P(2*t)
 R1=exact(exact(RR,r-2)-S*B(S)*K,r-S)

 v=lambda aa:C.from_dict({(0,i,j,k,0):q%p for (i,j,k),q in aa})
 q0=v(m0)
 qs=[q0]
 for le in (raw_coeff,raw_coeff_1):
  a,b,c,d=map(v,le)
  lhs=(t*a+eta*b)*P(2*t)+(t-eta)*P(t)*c+(t*z-eta)*d*P(t*z)
  assert lhs%(z-1)==0 and lhs%(z-2)==0
  exact(lhs%(z-S),K)
  exact(lhs%(z-r),S*B(S)*K+(r-S)*R1)
  qs.append(lhs//((z-1)*(z-2)*(z-S)*(z-r)))
 pn=lambda g:Fp([int(g.to_dict().get((0,0,0,0,j),0))for j in range(g.degrees()[4]+1)])
 guards=[r,r-1,r-2,r-S,S,S-1,S-2,T(S),B(r),(-9*S**3+21*S*S+8*S-20)*r+(6*S*S-18*S+8)*r*r+18*S**3-66*S*S+60*S,-9*S**3*r*r+36*S**3*r-36*S**3+6*S*S*r**3+15*S*S*r*r-130*S*S*r+148*S*S-24*S*r**3+50*S*r*r+84*S*r-160*S+24*r**3-92*r*r+80*r,Z0,P(2*t),t]
 Gu=(r-2)**2*S*(S-2)**2*guards[9]**2*guards[10]**3
 A=[];Bres=[];J=[]
 ak=(66*eta-33)%p
 assert (ak**4-990*ak*ak+179685)%p==0 and (4*ak**3-1980*ak)%p!=0
 def image_mult(q):
  ds={}
  for (a,z,r,s,t),c in q.to_dict().items():
   key=(0,z,r,s,t)
   ds[key]=(ds.get(key,0)+int(c)*pow(ak,a,p))%p
  return C.from_dict(ds)
 def image_poly(q):
  def mp(a):
   return (int(a.numerator)%p)*pow(int(a.denominator)%p,-1,p)
  return sum((pow(ak,i,p)*Fp([mp(a)for a in f.coeffs()])for i,f in enumerate(q)),Fp([]))
 for i,q in enumerate(qs[1:]):
  ax=exact(q0.resultant(q,'z'),Gu)

  aux=image_mult(Ast[i])
  assert ax!=0 and aux!=0 and ax*aux.leading_coefficient()==aux*ax.leading_coefficient()
  bx=exact(R1.resultant(ax,'r'),S**([32,44][i]))
  jt=pn(K.resultant(bx,'S'))
  A.append(ax);Bres.append(bx);J.append(jt)

 get=lambda f,i,k:C.from_dict({tuple(0 if j==i else a for j,a in enumerate(e)):int(v)for e,v in f.to_dict().items()if e[i]==k})
 norm=lambda f:pn(K.resultant(f,'S'))
 LK=pn(get(K,3,3))
 LR=norm(get(R1,2,3))//LK
 K1=pn(K.compose(h,z,r,C.constant(1),t))//Fp.gen()
 DS2=norm(S-2);DS5=norm(3*S-5);DS348=norm((S-3)*(9*S*S-46*S+60))
 P2n=pn(P(2*t))
 Rx1=R1.compose(h,z,C.constant(1),S,t)
 N1=norm(Rx1)
 V0n=3*r*r*S*S-4*r*r*S-8*r*r-9*r*S**3+29*r*S*S-28*r*S+20*r+18*S**3-66*S*S+60*S
 NV0=norm(R1.resultant(V0n,'r'))
 H=J[0].gcd(J[1])


 fmod=list(map(image_poly,facts));Lq,Rq,Pq,S1q,D2q,D5q,Dxq,R1q,Vq,t0=fmod
 assert all(f.degree()==qdeg(a) for f,a in zip(fmod,facts))
 assert all(f.gcd(f.derivative()).degree()==0 and all(f.gcd(h).degree()==0 for h in fmod[i+1:]) for i,f in enumerate(fmod))
 expected=[LK,LR,P2n,K1,DS2,DS5,DS348,N1//(Fp.gen()*Lq**3), NV0//(Lq**4*D2q*D5q*Dxq),Fp.gen()]
 assert [f.monic()for f in expected]==[f.monic()for f in fmod]
 assert [f.degree()for f in J]==[1898,2354]
 assert J[0].monic()==image_poly(Js[0]).monic()
 Art=image_poly(art)
 assert Art.degree()==1110 and J[0]%Art==0
 RR=J[0]//Art
 assert RR.degree()==788 and RR.monic()==image_poly(Jred[0]).monic()
 assert RR.gcd(Art).degree()==0
 # t is integral before considering the second projected equation. The
 # second *unstripped* outer resultant has integral coefficients; its
 # reduction is J[1] up to the unit K(t,0)^(44).
 assert pn(K.compose(h,z,r,C.constant(0),t)).degree()==0
 assert pn(K.compose(h,z,r,C.constant(0),t))!=0
 Q=RR.gcd(J[1]).monic()
 assert Q.degree()==576 and Q.gcd(Q.derivative()).degree()==0
 print('unit first leader and disjoint exact-artifact residue; second integral equation used only in residue',flush=True)
 GuS=R1.resultant(Gu,'r')
 RL=get(R1,2,3)
 BV=R1.resultant(V0n,'r')
 from flint import fq_default_ctx,fq_default_poly_ctx
 from collections import Counter
 counts=Counter()
 for name,pp in (('L',Lq),('R',Rq),('S1',S1q),('S2',D2q),('S5/3',D5q),('singular',Dxq),('r1',R1q),('V0',Vq),('ordinary',Q)):

  for f,m in pp.factor()[1]:
   assert m==1
   W=fq_default_ctx(modulus=f,var='j');Zc=fq_default_poly_ctx(W);tt=W.gen()
   assert tt!=0
   inp=[K,R1,RL,Gu,GuS,V0n,BV,*qs,*A,*Bres,*guards]
   pt=[tt**i for i in range(max(a.degrees()[4]for a in inp)+1)]
   def ev(g,idx,st=None,rt=None):
    gg=g.to_dict();ys=[W(0)for _ in range(g.degrees()[idx]+1)]
    ps=[W(1)] if st is None else [st**i for i in range(g.degrees()[3]+1)]
    pr=[W(1)] if rt is None else [rt**i for i in range(g.degrees()[2]+1)]
    for e,c0 in gg.items():
     co=W(int(c0))*pt[e[4]]
     if st is not None:co*=ps[e[3]]
     if rt is not None:co*=pr[e[2]]
     ys[e[idx]]+=co
    return Zc(ys)
   kk=ev(K,3)
   if name=='R':
    aux=ev(RL,3)
   elif name in ('S1','S2','S5/3','singular','r1'):
    aux=ev(GuS,3)
   else:aux=Zc([W(1)])
   BS=kk.gcd(ev(Bres[0],3)*aux).gcd(ev(Bres[1],3)*aux)
   counts[name]+=f.degree()
   if name=='L':
    assert kk.degree()==2 and BS.degree()==0
    continue
   assert kk.degree()==3 and BS.degree()==1
   ss=-BS[0]/BS[1]
   if name=='S1':
    RR1=ev(R1,2,ss)
    assert ss==1 and RR1.degree()==3
    assert RR1.gcd(ev(Gu,2,ss)).degree()==0
    continue
   if name=='S2':
    assert ss==2
    continue
   rr=ev(R1,2,ss)
   aux=ev(Gu,2,ss) if name in ('S5/3','singular','r1') else Zc([W(1)])
   BR=rr.gcd(ev(A[0],2,ss)*aux).gcd(ev(A[1],2,ss)*aux)
   if name=='R':
    assert ev(RL,3)(ss)==0 and rr.degree()==2 and BR.degree()==0
    continue
   assert rr.degree()==3 and BR.degree()==1
   rv=-BR[0]/BR[1]
   if name in ('S5/3','singular'):
    assert 2*ss-5!=0 and rv==(3*ss-5)*(ss-2)/(2*ss-5)
    assert ev(B(r),1,ss,rv)(0)==0
    continue
   if name=='r1':
    assert rv==1
    assert ev(Gu,2,ss)(W(1))!=0
    continue
   q0,q1,q2=[ev(a,1,ss,rv)for a in qs]
   assert all(a.degrees()[1]<=3 for a in qs) and max(a.degree()for a in (q0,q1,q2))==3
   qz=q0.gcd(q1).gcd(q2)
   assert qz.degree()==1
   zv=-qz[0]/qz[1]
   assert all(ev(w,1,ss,rv)(0)!=0 for w in guards)
   if name=='V0':
    assert kk.gcd(ev(BV,3))==BS and rr.gcd(ev(V0n,2,ss))==BR
    assert zv==0
   else:
    assert name=='ordinary' and zv not in (0,1,2,ss,rv)
    assert actual_raw_then_clean11(p,eta,W,Zc,tt,ss,rv,zv)=='clean11 original compatibility exclusion'
 assert dict(counts)=={'L':4,'R':16,'S1':3,'S2':4,'S5/3':4,'singular':12,'r1':19,'V0':40,'ordinary':576}
 print('all quartic artifact strata verified with actual-witness and unit-leader tests',flush=True)
 print('all 576 ordinary scale residues fail the original required clean eleventh',flush=True)
prove_residue(1697,216)
