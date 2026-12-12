# Shared-affine raw ninth at numerical zero: exact exclusion at all five hosts.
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
from itertools import permutations
paid=list(zip(*(B(x,v)for x,v in zip(X,V))))
paid_det=sum(((-1)**sum(a>b for i,a in enumerate(p)for b in p[i+1:])*prod(paid[i][j]for i,j in enumerate(p))for p in permutations(range(5))),s0)
assert (paid_det+fmpq(8,5)*(S-1)*S**3*(S-2)**3).n==0
mat=[list(a)+[Rat(int(i==j))for j in range(5)]for i,a in enumerate(paid)]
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

assert (U+5*r*(r-1)*(r-2)*(r-S)).n==0
dg=z*z*(z-2)*(z-S)
bc=[a/dg for a in Ds[:2]]
assert bc[0].n.resultant(bc[1].n,'z')==-S0*(S0-2)**2*(3*S0*S0-15*S0+20)**3/11664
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

from flint import fmpq_poly
p0=[a.compose(C.constant(0),r0,S0,u0)for a in poly]
h=p0[0].gcd(p0[1]).gcd(p0[2])
assert (zz.at(0)/Rat(h)).n==-2
assert (zz.at(0)/Rat(h)).d==(S0-2)*(r0-2)*(r0-1)*(r0-S0)
assert all(a%h==0 for a in p0)
p0=[a//h for a in p0]
co=lambda f,j,k:C.from_dict({tuple(0 if a==j else b for a,b in enumerate(e)):v for e,v in f.to_dict().items()if e[j]==k})
mu=9*S0**3-39*S0**2+50*S0-12
ms=fmpq_poly([-12,50,-39,9])
scalar=lambda a:fmpq_poly([a.to_dict().get((0,0,i,0),0)for i in range(a.degrees()[2]+1)])
back=lambda a:C.from_dict({(0,0,i,0):x for i,x in enumerate(a.coeffs())if x!=0})
assert [(f.degree(),k)for f,k in ms.numer().factor()[1]]==[(3,1)]
rr_num=6*S0**3-26*S0*S0+36*S0
rr_den=3*S0**3-15*S0*S0+24*S0-4
parts=[]
for i,j in [(0,1),(0,2),(1,2)]:
 a=p0[i].resultant(p0[j],'u')
 q0=mu**(2 if (i,j)==(0,1)else 1)*(r0*rr_den-rr_num)*(r0-1)**4*r0**6
 b,rem=divmod(a,q0);assert rem==0 and b.degrees()[1]==1
 parts.append(b)
J0=[parts[i].resultant(parts[j],'r')for i,j in [(0,1),(0,2),(1,2)]]
assert J0[0].gcd(J0[1]).gcd(J0[2])==S0*(3*S0*S0-15*S0+20)/3
print('original grade-six rows give the cubic exception or the rational eighth-clock formula',flush=True)
def inverse(a):
 g,u,v=scalar(a).xgcd(ms);assert g.degree()==0
 return back(u/g[0])
def remr(a,b):
 j=b.degrees()[1];inv=inverse(co(b,1,j))
 while a!=0 and a.degrees()[1]>=j:
  k=a.degrees()[1]
  a=(a-r0**(k-j)*co(a,1,k)*inv*b)%mu
 return a
def gg(a,b):
 while b!=0:a,b=b,remr(a,b)
 return a*inverse(co(a,1,a.degrees()[1]))%mu
y=[a%mu for a in p0]
zd=[co(f,3,0)for f in y];zu=[co(f,3,1)for f in y]
ds=[(zd[i]*zu[j]-zu[i]*zd[j])%mu for i,j in [(0,1),(0,2),(1,2)]]
H_gcd=gg(gg(*ds[:2]),ds[2])
assert H_gcd==r0**4*(r0-1)**3*(r0-(18*S0*S0-63*S0+90)/17)
gl=gg(gg(*zu[:2]),zu[2]);assert gl==r0*(r0-1)
ga=gg(H_gcd,gl);assert ga==r0*(r0-1)
# divide forbidden r factors for any actual finite r.
while H_gcd%r0==0:H_gcd=H_gcd//r0
while H_gcd%(r0-1)==0:H_gcd=H_gcd//(r0-1)
assert H_gcd==r0-(18*S0*S0-63*S0+90)/17

sh=-co(H_gcd,1,0)
assert H_gcd==r0-sh
def he(a,rh,uh):
 d=a.compose(z0,rh,S0,uh)%mu
 return d
us=None
for i in range(3):
 vl=he(zu[i],sh,C.constant(0))
 if vl!=0:
  us=-he(zd[i],sh,C.constant(0))*inverse(vl)%mu
  break
assert us is not None
assert all(he(a,sh,us)==0 for a in y)
rv=lambda a:he(a.n,sh,us)*inverse(he(a.d,sh,us))%mu
gua=[S, S-1,S-2, T, Rat(sh,rho=False),Rat(sh,rho=False)-1,Rat(sh,rho=False)-2,Rat(sh,rho=False)-S,Rat(us,rho=False),zz.at(0)]
assert all(rv(a)!=0 for a in gua)
tau=rv(-D[0].at(0)/E[0].at(0))
assert all((rv(a.at(0))+tau*rv(b.at(0)))%mu==0 for a,b in zip(D,E))
val=rv(zz.at(0))
W9=(rv(Wa(s0,zz.at(0)))+tau*rv(U))%mu
Ws=[C.constant(0),C.constant(0),rv(W[3]),rv(Wa(r,u))]
Vs=[C.constant(1),C.constant(-4),rv(V[3]),us]
old=[C.constant(1),C.constant(2),S0,sh]
ts=[rv(a.at(0))*inverse(vv)%mu for a,vv in zip(lg,Vs)]
assert sum((tt*vv for tt,vv in zip(ts,Vs)),C.constant(0))%mu==1
assert tau==0
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from collections import Counter
def check(p):
 Fp=fmpz_mod_poly_ctx(p)
 e5=Fp([-1,20,-120,300,-330,132])
 sb=Fp([-12,50,-39,9])
 if sb.gcd(sb.derivative()).degree()!=0:return None
 ass=[-f[0]/f[1] for f,m in e5.factor()[1]if f.degree()==1 and m==1]
 if len(ass)!=5:return None
 iv=lambda a:pow(a%p,-1,p)
 counts=Counter()
 for f,m in sb.factor()[1]:
  Wc=fq_default_ctx(modulus=f,var='j'); Pw=fq_default_poly_ctx(Wc)
  ss=Wc.gen();tt=Pw.gen()
  def ev(a):
   return sum((Wc((int(v.numerator)%p)*iv(int(v.denominator)))*ss**j for (o,r,j,w),v in a.to_dict().items()),Wc(0))
  assert all(ev(rv(x))!=0 for x in gua)
  oo=list(map(ev,old));ww=list(map(ev,Ws));weights=list(map(ev,ts))
  vv=ev(val); w9=ev(W9)
  for ee in ass:
   eta=int(ee)
   f5=Pw(list(map(Wc,[-1,20,-120,300,-330,132])))
   Pe=f5//(tt-Wc(eta));assert f5%(tt-Wc(eta))==0
   P=lambda x:Pe(x)
   p2=P(2*tt)
   k=8*P(ss*tt)-ss*ss*(3*ss*ss-15*ss+20)*p2
   M=vv*sum((a*(x*(tt*x-eta)*P(tt*x)+Wc(3)*iv(2)*(tt*x-eta)*w*p2)for a,x,w in zip(weights,oo,ww)),Pw([]))+Wc(3)*iv(2)*eta*p2*w9
   gcd=k.gcd(M)
   if k.degree()!=4:return None
   counts[(gcd.degree(),gcd[0]==0)]+=f.degree()
 return counts
assert check(1697)==Counter({(0,False):15})
print('cubic exception: exact eighth clock and amplitude, all 15 host/cubic residues fail the true raw marker',flush=True)
num=6*S0**3-26*S0*S0+36*S0;den=3*S0**3-15*S0*S0+24*S0-4
ys=[sum((co(f,1,i)*num**i*den**(f.degrees()[1]-i)for i in range(f.degrees()[1]+1)),C.constant(0))for f in p0]
h0=ys[0].gcd(ys[1]).gcd(ys[2])
JR=3*S0**3-11*S0*S0+12*S0+4
Q=3*S0*S0-13*S0+18
T0=3*S0*S0-15*S0+20
assert num-den==JR
assert h0==(den**3*u0+8*S0*S0*(S0-2)**2*T0*Q)/27
assert all(y%h0==0 for y in ys)
sp=[y//h0 for y in ys]
hres=None
for i,j in [(0,1),(0,2),(1,2)]:
 a=sp[i].resultant(sp[j],'u')
 hres=a if hres is None else hres.gcd(a)
assert hres==JR*mu*S0*S0*Q*Q*den**3/6561

fS=lambda a:Rat(a,rho=False)
br=fS(num)/fS(den);bu=-fS(co(h0,3,0))/fS(co(h0,3,1))
def eval_rat(a,xr,xu):
 def ee(pol):
  return sum((b*xr**j*fS(S0)**k*xu**l for (i,j,k,l),b in pol.to_dict().items()if i==0),s0)
 return ee(a.n)/ee(a.d)
rr0=lambda a:eval_rat(a,br,bu)
d0=rr0(D[0]);ee0=rr0(E[0]);tau=-d0/ee0
assert all((rr0(a)+tau*rr0(b)).n==0 for a,b in zip(D,E))
V9=rr0(zz);W9=rr0(Wa(s0,zz))+tau*rr0(U)
W8=rr0(Wa(r,u))

assert tau.n==0
assert all(rr0(a).n==0 for a in D)
eg=rr0(E[0]).n.gcd(rr0(E[1]).n).gcd(rr0(E[2]).n)
assert eg==(S0-1)*Q*JR*(S0-2)**2*S0**3/9
assert (V9-2*S*S*(3*S*S-13*S+16)*(3*S*S-13*S+18)/((S-1)*T*(S-2)**2)).n==0
assert (6*W9-(15*S+7)*V9).n==0
ww=[s0,s0,rr0(W[3]),W8]
xx=[s1,s2,S,br]
vv=[s1,Rat(-4),rr0(V[3]),bu]
zz0=[rr0(j)/v for j,v in zip(lg,vv)]
qvals=[s0,s1,S*S*T/8,s0]
# coefficients of (t-eta)P(t), t P(2t), eta P(2t), (tr-eta)P(tr).
fac0=zz0[0]
fac1=sum(j*x*(x*q+fmpq(3,2)*w)for x,w,q,j in zip(xx[1:],ww[1:],qvals[1:],zz0[1:]))
fac2=-sum(j*(x*q+fmpq(3,2)*w)for x,w,q,j in zip(xx[1:],ww[1:],qvals[1:],zz0[1:]))+fmpq(3,2)*W9/V9
fac3=zz0[3]*br

rankscale=8*S*(S-1)*fS(JR)*T*T*(S-2)**4
a5=9*S**5-78*S**4+327*S**3-782*S*S+964*S-392
a6=9*S**6-114*S**5+645*S**4-1876*S**3+2744*S*S-1712*S+336
assert (rankscale*fac0-32*S**3*fS(Q)*T*T*(S-2)**4).n==0
assert (rankscale*fac1-2*S**3*fS(JR)*T*fS(Q)*a5).n==0
assert (rankscale*fac2+S*S*fS(JR)*T*fS(Q)*a6).n==0
assert (rankscale*fac3+fS(den)**5).n==0
print('rational chart: exact recovery and zero tap, undivided origin marker coefficients checked',flush=True)

from flint import fmpz_mpoly_ctx,fmpq_mpoly_ctx
from math import gcd,isqrt
RK=fmpz_mpoly_ctx.get(('alpha','t','S'))
al,t,S=RK.gens()
f5=[-1,20,-120,300,-330,132]
A4=al**4-990*al*al+179685
assert all(isqrt(v)**2!=v for v in (990**2-4*179685,179685))
def at_host(E):
 red=lambda f:f%E
 e=red(al+33)
 pw=[red(e**i)*66**(4-i)for i in range(5)]
 def P(X):
  return red(sum((a*sum((X**(i-1-j)*pw[j]for j in range(i)),RK.constant(0))for i,a in enumerate(f5)if i),RK.constant(0)))
 assert red(sum(a*e**i*66**(5-i)for i,a in enumerate(f5)))==0
 T=3*S*S-15*S+20
 Q=3*S*S-13*S+18
 J=3*S**3-11*S*S+12*S+4
 D=3*S**3-15*S*S+24*S-4
 U=2*S*Q
 K0=8*P(t*S)-S*S*T*P(2*t)
 K=K0//(S-2);assert K*(S-2)==K0
 f=9*S**5-78*S**4+327*S**3-782*S**2+964*S-392
 g=9*S**6-114*S**5+645*S**4-1876*S**3+2744*S**2-1712*S+336
 A=32*S**3*Q*T*T*(S-2)**4
 B=2*S**3*J*T*Q*f
 C=-S*S*J*T*Q*g
 ppt=[P(t).to_dict().get((i,j,0),0)for j in range(5)for i in range(4)]
 pU=sum(RK.from_dict({(i,0,0):ppt[j*4+i]for i in range(4)})*(t*U)**j*D**(4-j)for j in range(5))
 M=red(A*(66*t-e)*P(t)+(B*66*t+C*e)*P(2*t)-(66*t*U-e*D)*pU)
 def prim(q):return q//gcd(*(int(a)for a in q.to_dict().values()))
 K,M=map(prim,(K,M))
 assert K.degrees()[1]==4 and M.degrees()[1]==5
 # These are true finite specialization degrees, not residue-only drops.
 k4=K.compose(al,t,RK.constant(4));m4=M.compose(al,t,RK.constant(4))
 assert k4.degrees()[1]==3 and m4.degrees()[1]==4
 N=prim(red(K.resultant(M,'t')))
 assert N.degrees()[2]==71
 art = S**10*(S-1)**4*(S-2)**8*T**4*J**4*(S-4)
 assert art.degrees()[2]==43
 RQ=fmpq_mpoly_ctx.get(('alpha','t','S'))
 cf=lambda a:RQ.from_dict({e:int(c)for e,c in a.to_dict().items()})
 Q1,rem=divmod(cf(N),cf(art));assert rem==0
 assert Q1.degrees()[2]==28
 return N,Q1,art,K,M
exact=[at_host(E)for E in (al,A4)]
print('raw ninth numerical-origin rational chart: both exact scale norms degree 71, exact artifact degree 43',flush=True)

from collections import Counter
from itertools import permutations,combinations
from math import prod
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
def mod_origin_nine(p,eta):
 C=fmpz_mod_mpoly_ctx.get(('t','S'),modulus=p)
 t,S=C.gens();zero=C.constant(0)
 Fp=fmpz_mod_poly_ctx(p)
 q5=Fp([-1,20,-120,300,-330,132]);pp,rem=divmod(q5,Fp([-eta,1]));assert rem==0
 P=lambda X:sum((int(c)*X**i for i,c in enumerate(pp.coeffs())),zero)
 T=3*S*S-15*S+20; Q=3*S*S-13*S+18;Q0=3*S*S-13*S+16
 JR=3*S**3-11*S*S+12*S+4;DR=3*S**3-15*S*S+24*S-4;UR=2*S*Q
 K0=8*P(t*S)-S*S*T*P(2*t)
 K=K0//(S-2); assert K0==K*(S-2)
 q5a=9*S**5-78*S**4+327*S**3-782*S*S+964*S-392
 q6a=9*S**6-114*S**5+645*S**4-1876*S*S*S+2744*S*S-1712*S+336
 A=32*S**3*Q*T*T*(S-2)**4
 B=2*S**3*JR*T*Q*q5a
 D=-S*S*JR*T*Q*q6a
 M=A*(t-eta)*P(t)+(B*t+D*eta)*P(2*t)-(t*UR-eta*DR)*sum((int(c)*(t*UR)**i*DR**(4-i)for i,c in enumerate(pp.coeffs())),zero)
 N=K.resultant(M,'t')
 pn=lambda g:Fp([int(g.to_dict().get((0,j),0))for j in range(g.degrees()[1]+1)])
 J=pn(N)
 mu=9*S**3-39*S*S+50*S-12
 guards=[S,S-1,S-2,T,Q,Q0,JR,DR,mu]
 idx=0 if 2*eta%p==1 else 1
 eq,er,ar,kx,mx=exact[idx];aa=(66*eta-33)%p
 def image(q):
  out=[0]*(q.degrees()[2]+1)
  for (i,j,k),v in q.to_dict().items():
   assert j==0
   vv=(int(v.numerator)%p)*pow(int(v.denominator)%p,-1,p)
   out[k]=(out[k]+vv*pow(aa,i,p))%p
  return Fp(out)
 Ar=image(ar)
 assert J.degree()==71 and J.monic()==image(eq).monic() and Ar.degree()==43
 d0,rem=divmod(J,Ar);assert rem==0
 assert d0.degree()==28 and d0.monic()==image(er).monic() and d0.gcd(Ar).degree()==0 and d0.gcd(d0.derivative()).degree()==0
 K4=K.compose(t,C.constant(4));M4=M.compose(t,C.constant(4))
 tpoly=lambda g:Fp([int(g.to_dict().get((i,0),0))for i in range(g.degrees()[0]+1)])
 K4,M4=map(tpoly,(K4,M4))
 assert K4.degree()==3 and M4.degree()==4 and K4.gcd(M4).degree()==0
 covered=0
 for f,m in d0.factor()[1]:
  assert m==1
  Df=f.degree();W=fq_default_ctx(modulus=f,var='j');Z=fq_default_poly_ctx(W);s=W.gen()
  ev=lambda a:Z([sum((W(int(c))*s**j for (ii,j),c in a.to_dict().items()if ii==i),W(0))for i in range(a.degrees()[0]+1)])
  assert all(ev(a)(0)!=0 for a in guards)
  k,m=ev(K),ev(M)
  assert k.degree()==4 and m.degree()==5
  Jt=k.gcd(m)
  assert Jt.degree()==1
  t0=-Jt[0]/Jt[1]
  assert t0!=0 and ev(P(2*t))(t0)!=0
  assert check_clean10(p,eta,W,Z,t0,s)==('clean10',4,0)
  covered+=Df
 assert covered==28
 print('exact degree-28 residual: all 28 scales fail the original clean tenth at host residue',eta,flush=True)

def check_clean10(p,eta,F,Z,t,S):
 iv=lambda a:pow(a%p,-1,p)
 x=Z.gen();u0=F(0);u1=F(1)
 T=3*S*S-15*S+20;Q=3*S*S-13*S+18
 JJ=3*S**3-11*S*S+12*S+4;DD=3*S**3-15*S*S+24*S-4
 r=2*S*Q/DD
 assert r not in (0,1,2,S)
 U=-8*S*S*(S-2)**2*T*Q/DD**3
 Vz=2*S*S*(3*S*S-13*S+16)*Q/((S-1)*T*(S-2)**2)
 assert U!=0 and Vz!=0
 Pp=[F(132),F(132*eta-330),F(132*eta**2-330*eta+300),F(132*eta**3-330*eta**2+300*eta-120),F(132*eta**4-330*eta**3+300*eta**2-120*eta+20)][::-1]
 P=lambda a:sum((v*a**i for i,v in enumerate(Pp)),u0)
 FF=lambda a:a*(132*a**5-330*a**4+300*a**3-120*a*a+20*a-1)
 dot=lambda a,b:sum((x*y for x,y in zip(a,b)),u0)
 B=lambda a,v:[a,a*a,a**3,v,a**4+iv(5)*(a-1)*v]
 rhs=lambda a,v:[iv(2)*(a*a-v),iv(3)*(a**3-v),iv(4)*(a**4+(a-2)*v),(1-a)*v,iv(5)*(a**5+(a*a+a-3)*v)]
 xx=list(map(F,[1,2,2]))+[S,S];vv=list(map(F,[1,-4,0]))+[S*S*(2-S),u0]
 ww=[u0,u0,F(-4)*iv(3),S*S*(S-1)*(3*S-7)*iv(3),-S**3*T*iv(12)]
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
 vv0=cf([(a-1)*b for a,b in zip(xx,vv)])
 w0=lambda a,v:dot(vv0,rhs(a,v))
 W8=w0(r,U);W9=w0(u0,Vz)
 assert W9==(15*S+7)*iv(6)*Vz
 marks=[F(1),F(2),S,r];rawval=[F(1),F(-4),vv[3],U];rawW=[u0,u0,ww[3],W8]
 Lg=lambda a:sum((v*prod((x-b)/(a-b)for b in marks if a!=b)for a,v in zip(marks,a)),Z([]))
 assert Lg(rawval)(0)==Vz
 th=F(eta)/t;nu=-F(3)*iv(2)*t*t*P(2*t)
 M=Lg([(FF(t*a)-nu*(a-th)*b)/v for a,v,b in zip(marks,rawval,rawW)])
 assert Vz*M(0)+nu*(-th)*W9==0
 ind=[[a**5 for a in xx],[a*a*b for a,b in zip(xx,vv)],ww]
 cb=[cf(row)for row in ind]
 sc=lambda i,a:iv(6)*a**6 if i==0 else u0
 LL=[];HH=[]
 for i,f in enumerate(cb):
  l2=(dot(f,rhs(F(2),u0))-sc(i,F(2)))/ww[2]
  lS=(dot(f,rhs(S,u0))-sc(i,S))/ww[4]
  l=((S-x)*l2+(x-2)*lS)/(S-2)
  LL.append(l)
  HH.append(Lg([(dot(f,rhs(a,v))-sc(i,a)-l(a)*w)/v for a,v,w in zip(marks,rawval,rawW)]))
 xx=xx+[r,u0];vv=vv+[U,Vz];ww=ww+[W8,W9]
 def f6(a,b,v,w,E):
  la=LL;H=HH
  drv=[(a0-1)*b0 for a0,b0 in zip(a,b)]
  ii=[[a0**5 for a0 in a],[a0*a0*b0 for a0,b0 in zip(a,b)],w]
  R=[list(row)+[rt]for row,rt in zip(zip(*(B(a0,b0)for a0,b0 in zip(a,b))),rhs(E,v))]
  for i,(f,l,y) in enumerate(zip(ii,la,H)):
   R.append([f0-l*d for f0,d in zip(f,drv)]+[sc(i,E)+v*y])
  R.append([nu*(E-th)*w for w in drv]+[FF(t*E)-v*M])
  return R
 def elim(R):
  R=[[Z([a])if a.__class__==u0.__class__ else a for a in row]for row in R]
  for j in range(5):
   k=next(i for i in range(j,5)if R[i][j]!=0)
   R[j],R[k]=R[k],R[j];d=R[j][j][0]
   for i in range(j+1,9):
    lam=R[i][j]/d;R[i]=[a-lam*b for a,b in zip(R[i],R[j])]
  return [row[5:]for row in R[5:]]
 def det(R):
  n=len(R)
  return sum(((-1)**sum(a>b for i,a in enumerate(jj)for b in jj[i+1:])*prod(R[i][j]for i,j in enumerate(jj))for jj in permutations(range(n))),Z([]))
 R=elim(f6(xx,vv,Z([]),ww,x))
 old=x*(x-2)*(x-S)
 mm=[det([R[i]for i in I])for I in combinations(range(4),3)]
 assert all(m%old==0 for m in mm)
 qq=[m//old for m in mm]
 g=qq[0]
 for a in qq[1:]:g=g.gcd(a)
 mdeg=max(a.degree()for a in qq)
 return ('clean10',mdeg,g.degree())

for eta in (849,216):mod_origin_nine(1697,eta)
