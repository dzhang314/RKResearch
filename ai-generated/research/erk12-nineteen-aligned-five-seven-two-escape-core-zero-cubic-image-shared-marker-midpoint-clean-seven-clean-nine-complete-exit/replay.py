# Exact midpoint nonfixed-raw-tenth proof, followed by the original clean-eleventh row.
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
from flint import fmpz_mpoly_ctx,fmpz_poly
import time
C=fmpz_mpoly_ctx.get(('z','r','S','t'))
z,r,S,t=C.gens();nil=C.constant(0)
T=lambda x:3*x*x-15*x+20
P=lambda x:132*x**4-264*x**3+168*x*x-36*x+2
B=lambda x:-3*S*S+2*S*x+11*S-5*x-10
def div(f,g):
 q,r0=divmod(f,g);assert r0==0
 return q
K=div(8*P(t*S)-S*S*T(S)*P(2*t),S-2)
Z0=r*(r-2)*(2*r-5)-S*T(r)
R1=div(div(8*S*B(r)*P(t*r)-r*r*T(S)*Z0*P(2*t),r-2)-S*B(S)*K,r-S)
v=lambda a:C.from_dict({(i,j,k,0):d for (i,j,k),d in a})
first=v(m0);rows=[]
for abc in (raw_coeff,raw_coeff_1):
 a,b,c,d=map(v,abc)
 raw=(2*t*a+b)*P(2*t)+(2*t-1)*c*P(t)+(2*t*z-1)*d*P(t*z)
 assert raw%(z-1)==0 and raw%(z-2)==0
 div(raw%(z-S),K)
 div(raw%(z-r),S*B(S)*K+(r-S)*R1)
 rows.append(raw//((z-1)*(z-2)*(z-S)*(z-r)))
Gamma=(-9*S**3+21*S*S+8*S-20)*r+(6*S*S-18*S+8)*r*r+18*S**3-66*S*S+60*S
Hv=-9*S**3*r*r+36*S**3*r-36*S**3+6*S*S*r**3+15*S*S*r*r-130*S*S*r+148*S*S-24*S*r**3+50*S*r*r+84*S*r-160*S+24*r**3-92*r*r+80*r
guard=(r-2)**2*S*(S-2)**2*Gamma**2*Hv**3
cf=lambda f,i,k:C.from_dict({tuple(0 if a==i else b for a,b in enumerate(e)):v for e,v in f.to_dict().items()if e[i]==k})
def premhor(f,A,j,x):
 n=A.degrees()[j]
 dd={}
 for ij,c in A.to_dict().items():
  i=ij[j];z=tuple(0 if h==j else k for h,k in enumerate(ij))
  dd.setdefault(i,{})[z]=c
 aa=[C.from_dict(dd.get(i,{}))for i in range(n+1)]
 a0,a1,a2,L=[cf(f,j,i)for i in range(4)]
 R0,R1,R2=aa[n-2],aa[n-1],aa[n]
 P0=C.constant(1)
 for i in range(n-3,-1,-1):
  P0*=L
  R0,R1,R2=P0*aa[i]-a0*R2,L*R0-a1*R2,L*R1-a2*R2
 return R0+x*R1+x*x*R2,n-2,L
def fast32(f,g,j):
 a,b,c,d=[cf(f,j,k)for k in range(3,-1,-1)]
 u,v,w=[cf(g,j,k)for k in range(2,-1,-1)]
 assert a!=0 and u!=0
 u2,v2,w2=u*u,v*v,w*w
 ac,ad,bd,cd=a*c,a*d,b*d,c*d
 return (a*a*w-a*b*v-2*ac*u+b*b*u)*w2+(ac*v2+(3*ad-b*c)*u*v+(c*c-2*bd)*u2)*w+(bd*u-ad*v)*v2+(d*d*u-cd*v)*u2

def pt(f,i,k):
 dd={}
 for ee,c in f.to_dict().items():
  if ee[i]!=k:continue
  assert all(ee[j]==0 for j in range(3) if j!=i)
  dd[ee[3]]=int(c)
 return fmpz_poly([dd.get(j,0)for j in range(max(dd,default=-1)+1)])
def coeffs_t(f,i):
 rr=[{} for j in range(f.degrees()[i]+1)]
 for ee,c in f.to_dict().items():
  assert all(ee[j]==0 for j in range(3) if j!=i)
  rr[ee[i]][ee[3]]=int(c)
 return [fmpz_poly([a.get(j,0)for j in range(max(a,default=-1)+1)])for a in rr]
def univ32(a,b,c,d,u,v,w):
 u2,v2,w2=u*u,v*v,w*w
 ac,ad,bd,cd=a*c,a*d,b*d,c*d
 return (a*a*w-a*b*v-2*ac*u+b*b*u)*w2+(ac*v2+(3*ad-b*c)*u*v+(c*c-2*bd)*u2)*w+(bd*u-ad*v)*v2+(d*d*u-cd*v)*u2
a0,a1,a2,LS=coeffs_t(K,2)
LR=cf(R1,1,3)
NR=pt(K.resultant(LR,'S'),2,0)
assert LS.degree()==4 and NR.degree()==20 and LR.compose(z,r,C.constant(0),t)!=0
J=[]; Ast=[]
for k,g in enumerate(rows):
 started=time.monotonic()
 aa=first.resultant(g,'z')
 a=div(aa,guard); Ast.append(a)
 print('exact raw midpoint first norm stripped',k,aa.degrees(),a.degrees(),flush=True)
 pp,ns,lc=premhor(R1,a,1,r)
 ex=pp.degrees()[1]+3*ns-a.degrees()[1]
 print('exact r pseudo',k,pp.degrees(),ex,flush=True)
 bb=fast32(R1,pp,1)
 print('exact r norm with leading multiplier',k,bb.degrees(),len(bb.to_dict()),flush=True)
 BB=div(bb,S**([32,44][k]))
 acs=coeffs_t(BB,2);m=len(acs)-1
 r0,r1,r2=acs[m-2],acs[m-1],acs[m]
 powL=fmpz_poly([1])
 for j in range(m-3,-1,-1):
  powL*=LS
  r0,r1,r2=powL*acs[j]-a0*r2,LS*r0-a1*r2,LS*r1-a2*r2
 assert r2!=0
 jj=univ32(LS,a2,a1,a0,r2,r1,r0)
 ex2=2+3*(m-2)-m
 den=LS**ex2*NR**ex
 j,rem=divmod(jj,den);assert rem==0
 J.append(j)
 print('exact raw midpoint projected degree',k,j.degree(),flush=True)

from flint import fmpq_poly
Cq=fmpq_poly
qq=lambda f:Cq(f.coeffs())
mon=lambda a:a/a[a.degree()]
def pd(a,b):
 q,r=divmod(a,b);assert r==0
 return q
def st(f):return qq(pt(K.resultant(f,'S'),2,0))
TX=Cq([0,1]);L=mon(qq(LS));R=mon(pd(qq(NR),L))
P2q=mon(qq(pt(P(2*t),2,0)))
K1=mon(pd(qq(pt(K.compose(z,r,C.constant(1),t),2,0)),TX))
DS2=mon(st(S-2));DS5=mon(st(3*S-5));DSx=mon(st((S-3)*(9*S*S-46*S+60)))
DS=DS2*DS5*DSx
V0num=3*r*r*S*S-4*r*r*S-8*r*r-9*r*S**3+29*r*S*S-28*r*S+20*r+18*S**3-66*S*S+60*S
for a in (first,*map(v,raw_coeff),*map(v,raw_coeff_1)):
 div(cf(a,0,0),V0num)
Rold=R1.compose(z,C.constant(1),S,t)
Dold=mon(pd(st(Rold),TX*L**3))
DV0=mon(pd(st(R1.resultant(V0num,'r')),L**4*DS))
fact=[L,R,P2q,K1,DS2,DS5,DSx,Dold,DV0,TX]
assert [a.degree()for a in fact]==[4,16,4,3,4,4,12,19,40,1]
Art=L**112*R**7*P2q**12*K1**9*DS2**21*DS5**18*DSx**16*Dold**3*DV0*TX**30
assert Art.degree()==1110
Jred=[pd(qq(a),Art)for a in J]
assert [f.degree()for f in Jred]==[788,1244]
Qtrue=mon(Jred[0].gcd(Jred[1]))
assert Qtrue.degree()==576
print('both exact norms preserve degrees 1898/2354; exact artifact degree 1110 and genuine scale degree 576',flush=True)
def fq_mod(f):
 def tr(a):return a%f
 def inv(x):
  g,u,v=x.xgcd(f)
  assert g.degree()==0 and g[0]!=0 and tr(x*u)==g
  return tr(u/g[0])
 def trim(a):
  while a and a[-1]==0:a.pop()
  return a
 def g2(a,b):
  a,b=trim([tr(x)for x in a]),trim([tr(x)for x in b])
  while b:
   i=inv(b[-1])
   while len(a)>=len(b):
    d=len(a)-len(b);q=tr(a[-1]*i)
    for k,v in enumerate(b):a[k+d]=tr(a[k+d]-q*v)
    trim(a)
   a,b=b,a
  if not a:return a
  u=inv(a[-1])
  return [tr(u*x)for x in a]
 def gcd(ls):
  g=ls[0]
  for a in ls[1:]:g=g2(g,a)
  return g
 def ev(g,s,i):
  a=Cq([])
  for q in reversed(coeffs_t(g,i)):
   a=tr(a*s+qq(q))
  return a
 return gcd,ev
Rz=lambda a,x:a.compose(z,C.constant(x),S,t)
Sz=lambda a,x:a.compose(z,r,C.constant(x),t)
K1fac=K1.numer().factor()[1]
assert sorted((f.degree(),m)for f,m in K1fac)==[(1,1),(2,1)]
for f,m in K1fac:
 gcd,ev=fq_mod(mon(Cq(f.coeffs())))
 g=gcd([[qq(v)for v in coeffs_t(Sz(a,1),1)]for a in (R1,*Ast)])
 assert len(g)==4 and g[-1]==1
Doldfac=Dold.numer().factor()[1]
assert [(f.degree(),m)for f,m in Doldfac]==[(19,1)]
for f,m in Doldfac:
 gcd,ev=fq_mod(mon(Cq(f.coeffs())))
 g=gcd([[qq(v)for v in coeffs_t(a,2)]for a in (K,Rold)])
 assert len(g)==2 and g[-1]==1
 assert all(ev(Rz(a,1),-g[0],2)==0 for a in Ast)
print('exact S=1 and r=1 finite witnesses in the stripped original projections',flush=True)

# Exact singular r-star witness for both raw marker minors, including the one
# not used in the standalone fixed-clock proof.
Cx=fmpq_mpoly_ctx.get(('z','r','S','t'))
X,Rx,Sx,Tx=Cx.gens()
cp=lambda f:Cx.from_dict({ij:int(v)for ij,v in f.to_dict().items()})
GS=(Sx-2)*(Sx-3)*(3*Sx-5)*(9*Sx*Sx-46*Sx+60)
rb=lambda f:f%GS
sco=lambda f:Cq([f.to_dict().get((0,0,j,0),0)for j in range(f.degrees()[2]+1)])
sxp=lambda f:Cx.from_dict({(0,0,j,0):v for j,v in enumerate(f.coeffs())if v!=0})
def invGs(f):
 a,b=sco(f),sco(GS)
 g,u,v=a.xgcd(b);assert g.degree()==0 and g[0]!=0
 return sxp(u/g[0])
rstar=rb((3*Sx-5)*(Sx-2)*invGs(2*Sx-5))
assert all(rb(cp(a).compose(X,rstar,Sx,Tx))==0 for a in (B(r),Gamma))
mk=lambda a:Cx.from_dict({(i,j,k,0):v for (i,j,k),v in a})
assert all(rb(mk(a).compose(X,rstar,Sx,Tx))==0 for a in [m0,*raw_coeff,*raw_coeff_1])
w=rb(cp(R1).compose(X,rstar,Sx,Tx))
Ki=cp(K)
cfi=lambda f,j:Cx.from_dict({(a,b,c,0):v for (a,b,c,i),v in f.to_dict().items()if i==j})
Ki_inv=invGs(cfi(Ki,4))
while w!=0 and w.degrees()[3]>=4:
 j=w.degrees()[3]
 w=rb(w-rb(cfi(w,j)*Ki_inv)*Tx**(j-4)*Ki)
assert w==0
print('both exact raw marker minors vanish at the full singular witness; true R1 also vanishes',flush=True)

exact_J=J;exact_fact=fact;exact_Art=Art;exact_Qtrue=Qtrue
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
 int_to_res=lambda g:C.from_dict({(0,*key):int(v)%p for key,v in g.to_dict().items()})
 for i,q in enumerate(qs[1:]):
  ax=exact(q0.resultant(q,'z'),Gu)
  assert ax*8==int_to_res(Ast[i])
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

 pnQ=lambda z:Fp([(int(c.numerator)%p)*pow(int(c.denominator)%p,-1,p) for c in z.coeffs()])
 assert [j.degree()for j in J]==[1898,2354]
 assert all(j.monic()==pnQ(Cq(f.coeffs())).monic()for j,f in zip(J,exact_J))
 fmod=list(map(pnQ,exact_fact)); Lq,Rq,Pq,S1q,D2q,D5q,Dxq,R1q,Vq,zeroq=fmod
 assert all(f.degree()==a.degree()for f,a in zip(fmod,exact_fact))
 assert all(f.gcd(f.derivative()).degree()==0 and all(f.gcd(h).degree()==0 for h in fmod[i+1:])for i,f in enumerate(fmod))
 assert pnQ(exact_Art).degree()==1110 and pnQ(exact_Qtrue).degree()==576
 res=[f//pnQ(exact_Art)for f in J]
 Q=pnQ(exact_Qtrue)
 assert res[0].gcd(res[1])==Q.monic() and Q.gcd(pnQ(exact_Art)).degree()==0
 assert Q.gcd(Q.derivative()).degree()==0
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
   elif name in ('S2','S5/3','singular'):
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
    assert ss==1
    continue
   if name=='S2':
    assert ss==2
    continue
   rr=ev(R1,2,ss)
   aux=ev(Gu,2,ss) if name in ('S5/3','singular') else Zc([W(1)])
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
 print('verified all exact artifact finite-lift strata including 40 genuine z=0 lifts, not residue discards',flush=True)
 print('all 576 ordinary unit-guarded scales fail the original clean-eleventh compatibility',flush=True)

prove_residue(1697,849)
