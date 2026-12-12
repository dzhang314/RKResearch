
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







from flint import fmpq_mpoly_ctx,fmpz_mpoly_ctx,fmpq_poly,fmpq,fmpz_mod_poly_ctx
from math import lcm,gcd
from itertools import permutations

def exact_fixed_calc():
 C=fmpq_mpoly_ctx.get(('h','z','r','S','t','be','al'))
 h,z,r,S,t,be,al=C.gens(); e=(al+33)/66; xi=(be+33)/66; nil=C.constant(0)
 E4=al**5-990*al**3+179685*al
 B4=be**4+be**3*al+be**2*al**2+be*al**3+al**4-990*(be**2+be*al+al**2)+179685
 red=lambda a:(a%B4)%E4
 Aa=fmpq_poly([0,179685,0,-990,0,1])
 assert Aa.gcd(Aa.derivative()).degree()==0
 D5=lambda a:132*a**5-330*a**4+300*a**3-120*a*a+20*a-1
 assert red(D5(e))==red(D5(xi))==0
 iv=lambda n:fmpq(1,n)
 co=[-1,20,-120,300,-330,132]
 P=lambda X:red(sum((a*sum((X**(i-1-j)*e**j for j in range(i)),nil) for i,a in enumerate(co) if i),nil))
 F=lambda X:X*(132*X**5-330*X**4+300*X**3-120*X*X+20*X-1)
 T=lambda X:3*X*X-15*X+20
 B=lambda X:-3*S*S+2*S*X+11*S-5*X-10
 def div(a,b):
  q,r0=divmod(a,b)
  assert red(r0)==0
  return red(q)
 P2=P(2*t)
 K=div(8*P(t*S)-S*S*T(S)*P2,S-2)
 Z0=r*(r-2)*(2*r-5)-S*T(r)
 R1=div(div(8*S*B(r)*P(t*r)-r*r*T(S)*Z0*P2,r-2)-S*B(S)*K,r-S)

 GS=(S-2)*(S-3)*(3*S-5)*(9*S*S-46*S+60)
 cf=lambda f,i,k:C.from_dict({tuple(0 if a==i else b for a,b in enumerate(e)):v for e,v in f.to_dict().items()if e[i]==k})
 spol=lambda f:fmpq_poly([f.to_dict().get((0,0,0,i,0,0,0),0)for i in range(f.degrees()[3]+1)])
 fromS=lambda f:C.from_dict({(0,0,0,i,0,0,0):v for i,v in enumerate(f.coeffs())if v!=0})
 Bden=2*S-5
 Kg=cf(K,4,4)
 def inv_s(f):
  a,b=spol(f),spol(GS)
  g,u,v=a.xgcd(b); assert g.degree()==0 and g[0]!=0 
  return fromS(u/g[0])
 rr=red(((3*S-5)*(S-2)*inv_s(Bden))%GS)
 rd=lambda a:red(a%GS)
 assert rd(B(rr))==0
 assert rd((-9*S**3+21*S*S+8*S-20)*rr+(6*S*S-18*S+8)*rr*rr+18*S**3-66*S*S+60*S)==0
 inK=inv_s(Kg)
 assert rd(Kg*inK)==1
 def test_poly(q):
  v=rd(q.compose(h,z,rr,S,t,be,al))
  ds=v.degrees()[4]if v!=0 else -1
  while v!=0 and v.degrees()[4]>=4:
   k=v.degrees()[4]
   v=rd(v-rd(cf(v,4,k)*inK)*t**(k-4)*K)
  return v

 to_poly=lambda a:C.from_dict({(0,i,j,k,0,0,0):n for (i,j,k),n in a})
 assert all(rd(to_poly(a).compose(h,z,rr,S,t,be,al))==0 for a in [m0,*raw_coeff])
 assert test_poly(R1)==0 and P(xi)==0
 ax=lambda a,n:red(sum((cc*xi**i*t**(n-i)*r**j*S**k for (i,j,k),cc in a),nil))
 hg=ax(m0,3)
 a,b,c,d=(ax(q,7)for q in raw_coeff)
 hm=red((t*a+e*b)*P2+(t-e)*P(t)*c)
 print('ordered-pair algebra and exact singular witness: characteristic zero')
 CF=C
 CZ=fmpz_mpoly_ctx.get(('h','z','r','S','t','be','al'))
 def zi(f):
  d=f.to_dict(); c=lcm(*(int(v.denominator)for v in d.values()))
  vals={ij:int(v*c)for ij,v in d.items()}
  gg=gcd(*vals.values())
  assert all(c%p and gg%p for p in (1609,1697))
  return CZ.from_dict({ij:v//gg for ij,v in vals.items()})
 K,R1,hg,hm,GS=map(zi,(K,R1,hg,hm,GS))
 C=CZ; h,z,r,S,t,be,al=C.gens(); E4=al**5-990*al**3+179685*al
 B4=be**4+be**3*al+be**2*al**2+be*al**3+al**4-990*(be**2+be*al+al**2)+179685
 red=lambda a:(a%B4)%E4
 def mul(*a):
  v=C.constant(1)
  for b in a:v=red(v*b)
  return v
 def rpwr(a,n):
  b=C.constant(1)
  while n:
   if n&1:b=mul(a,b)
   n//=2
   if n:a=mul(a,a)
  return b
 def fast32(f,g,j):
  a,b,c,d=[cf(f,j,k)for k in range(3,-1,-1)]
  u,v,w=[cf(g,j,k)for k in range(2,-1,-1)]
  assert a!=0 and u!=0
  u2,v2,w2=mul(u,u),mul(v,v),mul(w,w)
  ab,ac,ad,bd,cd=mul(a,b),mul(a,c),mul(a,d),mul(b,d),mul(c,d)
  aw,bv,cu=mul(a,w),mul(b,v),mul(c,u)
  term0=mul(mul(a,aw)-mul(a,bv)-2*mul(a,cu)+mul(b,b,u),w2)
  term1=mul(mul(ac,v2)+mul(3*ad-mul(b,c),u,v)+mul(mul(c,c)-2*bd,u2),w)
  term2=mul(bd*u-ad*v,v2)+mul(mul(d,d,u)-cd*v,u2)
  return red(term0+term1+term2)
 def prem(c0,a,j,x):
  n0=c0.degrees()[j]
  b=cf(c0,j,n0)
  steps=0
  while a!=0 and a.degrees()[j]>=n0:
   m=a.degrees()[j]
   a=red(b*a-cf(a,j,m)*x**(m-n0)*c0)
   assert a==0 or a.degrees()[j]<m
   steps+=1
  assert a!=0
  return a,steps,b

 def premhor(f,A,j,x):
  aa=[None]*(A.degrees()[j]+1)
  dd={}
  for ij,c in A.to_dict().items():
   i=ij[j];z=tuple(0 if h==j else k for h,k in enumerate(ij))
   dd.setdefault(i,{})[z]=c
  for i in range(len(aa)):
   aa[i]=C.from_dict(dd.get(i,{}))
  n=len(aa)-1
  assert n>=3 and f.degrees()[j]==3
  a0,a1,a2,L=[cf(f,j,i)for i in range(4)]
  R0,R1,R2=aa[n-2],aa[n-1],aa[n]
  P0=C.constant(1)
  for i in range(n-3,-1,-1):
   P0=mul(P0,L)
   R0,R1,R2=mul(P0,aa[i])-mul(a0,R2),mul(L,R0)-mul(a1,R2),mul(L,R1)-mul(a2,R2)
  return R0+x*R1+x*x*R2,n-2,L
 def rtdiv(k,v): # exact t division in the common quartic field
  def tr(a,n):return C.from_dict({e:c for e,c in a.to_dict().items()if e[4]<n})
  def rev(a,n):return C.from_dict({tuple(n-k if i==4 else k for i,k in enumerate(e)):c for e,c in a.to_dict().items()})
  n=k.degrees()[4];m=v.degrees()[4];assert n>=m
  rk,rv=rev(k,n),rev(v,m)
  h0=cf(rv,4,0)
  assert h0.degrees()[5:]==(0,0)
  one=C.constant(1);ini=C.constant(fmpq(1)/h0.leading_coefficient())
  mm=1;size=n-m+1
  while mm<size:
   mm=min(mm*2,size)
   ini=red(tr(ini*(2-tr(rv*ini,mm)),mm))
  q=rev(red(tr(rk*ini,size)),n-m)
  assert red(q*v-k)==0
  return q

 Lb=cf(R1,2,3); Ls=cf(K,3,3); Nm=fast32(K,Lb,3)
 G20=red(K.resultant(GS,'S'))
 exacts=[]; leaders=[]
 for yy in (hg,hm):
  ra,ns,lb=premhor(R1,yy,2,r)
  ex=ra.degrees()[2]+3*ns-yy.degrees()[2]
  leaders.append(cf(ra,2,2))
  bb=fast32(R1,ra,2)
  sa,ts,ls=premhor(K,bb,3,S)
  ex2=sa.degrees()[3]+3*ts-bb.degrees()[3]
  leaders.append(cf(sa,3,2))
  jj=fast32(K,sa,3)
  fac=mul(rpwr(ls,ex2),rpwr(Nm,ex))
  CZ0=C;E0=E4;B0=B4
  C=CF; E4=CF.from_dict({ij:int(a)for ij,a in E4.to_dict().items()});B4=CF.from_dict({ij:int(a)for ij,a in B4.to_dict().items()})
  pp=rtdiv(CF.from_dict({ij:int(a)for ij,a in jj.to_dict().items()}),CF.from_dict({ij:int(a)for ij,a in fac.to_dict().items()}))
  C=CZ0;E4=E0;B4=B0
  exacts.append(pp)
  C=CZ0
 CZ0=C;E0=E4;B0=B4
 C=CF
 cq=lambda G:CF.from_dict({ij:int(a)for ij,a in G.to_dict().items()})
 E4=cq(E4);B4=cq(B4)
 Lq,Gq=map(cq,(Ls,G20))
 assert Lq.degrees()[4]==4 and Gq.degrees()[4]==20
 D=mul(rpwr(Lq,21),rpwr(Gq,3))
 assert D.degrees()[4]==144
 assert [a.degrees()[4]for a in exacts]==[410,459]
 jred=[rtdiv(a,D)for a in exacts]
 assert [a.degrees()[4]for a in jred]==[266,315]

 print('ordered-pair exact norms 410 and 459, each with exact artifact divisor 144')
 from flint import fmpz_mod_poly_ctx
 from itertools import permutations
 pp=1609;Cp=fmpz_mod_poly_ctx(pp)
 def out_mp(f,w,x):
  aa=(66*w-33)%pp;bb=(66*x-33)%pp
  out={}
  for (h,z,r,s,i,j,k),v in f.to_dict().items():
   v=fmpq(v)
   den=int(v.denominator)%pp; assert den!=0
   ij=(h,z,r,s,i)
   out[ij]=(out.get(ij,0)+pow(bb,j,pp)*pow(aa,k,pp)*(int(v.numerator)%pp)*pow(den,-1,pp))%pp
  return out
 def out_at(f,w,x):
  dd=out_mp(f,w,x)
  assert all(h+z+r+s==0 for h,z,r,s,i in dd)
  return Cp([dd.get((0,0,0,0,i),0)for i in range(f.degrees()[4]+1)])
 for w,x in permutations((256,464,805,1146,1354),2):
  aa,bb=[out_at(f,w,x)for f in jred]
  assert (aa.degree(),bb.degree())==(266,315) and aa.gcd(bb).degree()==0
  assert all(any(out_mp(a,w,x).values())for a in leaders)
 print('all 20 split embeddings retain both exact degrees, pseudoremainder leaders, and constant residual gcd')
 return exacts,Lq,Gq,out_at

exact_ordered=exact_fixed_calc()

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx

def verify_fixed(p,eta,xi,exact_record):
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


 alt=lambda a,n:sum((cc*pow(xi,i,p)*t**(n-i)*r**j*S**k for (i,j,k),cc in a),nil)
 hostgrade=alt(m0,3)
 a,b,c,d=(alt(q,7)for q in raw_coeff)
 assert P(C.constant(xi))==0
 hostmarker=(t*a+eta*b)*P(2*t)+(t-eta)*P(t)*c
 pn=lambda f:Fp([int(f.to_dict().get((0,0,0,0,i),0))for i in range(f.degrees()[4]+1)])
 up=[]; Bs=[];As=[hostgrade,hostmarker]
 for name,a in [('raw if at host',hostgrade),('undivided marker at host',hostmarker)]:
  b=R1.resultant(a,'r'); c=K.resultant(b,'S')
  f=pn(c);up.append(f);Bs.append(b)
 g=up[0].gcd(up[1]);


 GS=(S-2)*(S-3)*(3*S-5)*(9*S*S-46*S+60)
 G20=pn(K.resultant(GS,'S'))
 L=pn(C.from_dict({(0,0,0,0,e):int(v)for (h,z,r,i,e),v in K.to_dict().items()if i==3}))
 assert (L.degree(),G20.degree())==(4,20)
 assert L.gcd(G20).degree()==0 and L.gcd(L.derivative()).degree()==0 and G20.gcd(G20.derivative()).degree()==0
 assert up[0].gcd(up[1])==(L**21*G20**3).monic()
 ex,le,ge,out_at=exact_record
 assert all(z.monic()==out_at(a,eta,xi).monic()for z,a in zip(up,ex))
 assert L.monic()==out_at(le,eta,xi).monic() and G20.monic()==out_at(ge,eta,xi).monic()
 from flint import fq_default_ctx,fq_default_poly_ctx
 nL=nG=0
 for tag,fi in (('L',L),('G',G20)):
  for g,m in fi.factor()[1]:
   assert m==1
   W=fq_default_ctx(modulus=g,var='j');Z=fq_default_poly_ctx(W);t0=W.gen()
   def ev(c,s=None):
    dd=c.to_dict();j=3 if s is None else 2
    return Z([sum((W(int(x))*t0**e*(s**d if s is not None else W(1))for (a,b,r,d,e),x in dd.items()if (d if s is None else r)==i),W(0))for i in range(c.degrees()[j]+1)])
   k=ev(K);Sg=k.gcd(ev(Bs[0])).gcd(ev(Bs[1]))
   assert t0!=0
   if tag=='L':
    assert k.degree()==2 and Sg.degree()==0
    nL+=g.degree()
   else:
    assert k.degree()==3 and Sg.degree()==1
    S0=-Sg[0]/Sg[1]
    assert (S0-2)*(S0-3)*(3*S0-5)*(9*S0*S0-46*S0+60)==0
    assert 2*S0-5!=0
    eqr=ev(R1,S0);gg=eqr.gcd(ev(As[0],S0)).gcd(ev(As[1],S0))
    assert eqr.degree()==3 and gg.degree()==1
    rt=-gg[0]/gg[1]
    assert rt==(3*S0-5)*(S0-2)/(2*S0-5)
    nG+=g.degree()
 assert (nL,nG)==(4,20)
 print('pair',eta,xi,': four leading and twenty singular lifts checked')

for a,b in permutations((256,464,805,1146,1354),2):verify_fixed(1609,a,b,exact_ordered)
