
# Exact cancellation in the d(S)=0 two-raw chart, then the true clean10 row.
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from math import isqrt
prefix=Path(__file__).resolve().parent.parent
def load(suffix):
 return run_path(str(next(prefix.glob('*'+suffix+'/replay.py'))))
with redirect_stdout(StringIO()):
 _base=load('shared-marker-clean-seven-nonzero-raw-nine-conic-zero-tap')
 _dcon=load('raw-nine-double-conic-exit')
globals().update({n:v for n,v in _base.items()if not n.startswith('__')})
try_clean=_dcon['try_clean']
assert all(isqrt(v)**2!=v for v in (990**2-4*179685,179685))

# z0,r0 repurposed as R,P; u0 is the clean receiver.
RR=Rat(z0); PP=Rat(r0)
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
rhs=[s2r(fmpq(1,2),b2r(x2,Vpair)),s2r(fmpq(1,3),b2r(x3,Vpair)),s2r(fmpq(1,4),a2(x4,m2r(b2r(s01,(s2,s0)),Vpair))),s2r(-1,drv),s2r(fmpq(1,5),a2(x5,m2r(b2r(a2(x2,s01),(Rat(3),s0)),Vpair)))]
Wpair=d2r(UU,rhs)

# Exact paired undivided marker before prescribing any one raw clock.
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
uR=co(S2,0,1).compose(z0,r0,S0,u0)%D0p
assert uR.degrees()[1]==0 and uR.gcd(D0p).degrees()==(0,0,0,0)
vR=co(S2,0,0)%D0p;assert co(S2,0,2)%D0p==0
def onD(x):
 h=max(v.degrees()[0]for v in mm)
 return sum((co(x,0,j)*(-vR)**j*uR**(h-j)for j in range(h+1)),C.constant(0))%D0p
dd=list(map(onD,mm))

from flint import fmpq_poly
smod=asqp(D0p);svar=fmpq_poly([0,1]);zero=fmpq_poly();one=fmpq_poly([1])
def sk(x):return x%smod
def sinv(x):
 g,u,v=x.xgcd(smod)
 assert g.degree()==0 and g[0]!=0
 return sk(u/g[0])
def cv(x):return sk(x) if isinstance(x,fmpq_poly)else fmpq_poly([x])
def trim(a):
 while a and a[-1]==0:a.pop()
 return a
def pnorm(a):
 if not a:return []
 il=sinv(a[-1])
 return [sk(c*il)for c in a]
def pmul(a,b):
 if not a or not b:return []
 h=[zero for j in range(len(a)+len(b)-1)]
 for i,v in enumerate(a):
  for j,w in enumerate(b):h[i+j]+=v*w
 return trim(list(map(sk,h)))
def padd(a,b):
 n=max(len(a),len(b))
 return trim([(a[i]if i<len(a)else zero)+(b[i]if i<len(b)else zero)for i in range(n)])
def pdiv(a,b):
 assert b
 a=list(a);bi=sinv(b[-1]);q=[zero for j in range(max(0,len(a)-len(b)+1))]
 while len(a)>=len(b):
  j=len(a)-len(b);q[j]=sk(a[-1]*bi)
  for i,x in enumerate(b):a[j+i]=sk(a[j+i]-q[j]*x)
  trim(a)
 return trim(q),a
def pgcd(a,b):
 while b:a,b=b,pdiv(a,b)[1]
 return pnorm(a)
def assemble(a):return trim([sk(asqp(co(a,1,i)))for i in range(a.degrees()[1]+1)])
def evalP(a,x):
 g=[]
 for f in reversed(a):g=padd(pmul(g,x),[f])
 return g
Pvar=[zero,one]
PS=assemble(vR)
uRa=sk(asqp(uR));RS=[-sk(sinv(uRa)*v)for v in PS]
assert S2%D0p==uR*z0+vR
def realized(f):
 f=onD(f)
 return assemble(f)
# Use unscaled exact guard images (common unit powers disappear in monic gcds).
def onP(f):
 a=zero
 rr=[]
 for i in range(f.degrees()[0]+1):rr.append(assemble(co(f,0,i)))
 u=[]
 for b in reversed(rr):u=padd(pmul(u,RS),b)
 return u
def valueQ(x):
 return padd(padd(Pvar,[-sk(x*c)for c in RS]),[sk(x*x)])
pd0=[
 Pvar,valueQ(one),valueQ(cv(2)),valueQ(svar),
 padd(pmul(RS,RS),[zero,cv(-4)]),onP(sym(F1)),onP(sym(Hx)),
]
assert len(smod.factor()[1])==1 and smod.factor()[1][0][1]==1
dec=[assemble(x)for x in dd]
h=dec[0]
for a in dec[1:]:h=pgcd(a,h)

assert len(h)==4 and not pdiv(pd0[5],h)[1]
assert all(len(pgcd(v,h))-1==j for v,j in zip(pd0,(0,0,1,1,0,3,2)))
print('d=0: exact conic solves the clock sum; the raw marker loses only nonzero amplitude factors',flush=True)

CC=fmpq_mpoly_ctx.get(('t','P','S','eta'))
tt,pp,ss,hh=CC.gens()
cf0=lambda f,i,k:CC.from_dict({tuple(0 if j==i else e0 for j,e0 in enumerate(e)):v for e,v in f.to_dict().items()if e[i]==k})
pa=lambda cs:CC.from_dict({(0,i,j,0):v for i,c in enumerate(cs)for j,v in enumerate(c.coeffs())if v!=0})
D=pa([smod])
g5=[-1,20,-120,300,-330,132]
Eg=sum(v*hh**i for i,v in enumerate(g5))
red=lambda p:(p%D)%Eg
Es=lambda x:pa([sinv(asqp(C.from_dict({(0,0,e[2],0):v for e,v in x.to_dict().items()})))])
Hc=[sum(g5[i]*hh**(i-1-j) for i in range(j+1,6))for j in range(5)]
Hp=lambda x:sum(a*x**i for i,a in enumerate(Hc))
K=red((8*Hp(tt*ss)-ss*ss*(3*ss*ss-15*ss+20)*Hp(2*tt))//(ss-2))
assert K.degrees()[0]==4
lc=cf0(K,0,4)
assert lc.degrees()[1]==lc.degrees()[3]==0
ym=Es(lc)
assert red(ym*lc)==1
K=red(ym*K)
def redK(f):
 f=red(f)
 while f!=0 and f.degrees()[0]>=4:
  j=f.degrees()[0];f=red(f-cf0(f,0,j)*tt**(j-4)*K)
 return f
def plcm(a,b):
 o,r=pdiv(a,pgcd(a,b));assert not r
 return pnorm(pmul(o,b))
ch=plcm(plcm(pd0[1],pd0[2]),pd0[3])
assert len(ch)==6 and len(pgcd(ch,h))==2
cv0=[]
for p in dec:
 o,r=pdiv(p,h);assert not r
 cv0.append(pa(o))
M=redK(cv0[0]*(tt-hh)*Hp(tt)+(cv0[1]*tt+hh*cv0[2])*Hp(2*tt)+sum((Hc[j]*tt**j*(tt*cv0[3+j]+hh*cv0[8+j])for j in range(5)),CC.constant(0)))
def divp(a,b):
 n=b.degrees()[1];assert cf0(b,1,n)==1
 ans=CC.constant(0)
 while a!=0 and a.degrees()[1]>=n:
  j=a.degrees()[1];x=cf0(a,1,j)*pp**(j-n)
  ans+=x;a=redK(a-x*b)
 return ans,a
obs,rm=divp(M,pa(ch))
assert rm==0 and obs.degrees()==(3,1,2,4)
print('d=0: all exact old-clock factors divide the marker; remaining equation is linear in raw clock product',flush=True)

from flint import fmpz_mod_poly_ctx,fq_default_poly_ctx,fq_default_ctx
def probe(p,eta,sk):
 Fp=fmpz_mod_poly_ctx(p)
 a=(66*eta-33)%p
 qq=Fp([179685,0,-990,0,1]);dd=Fp([-4,24,-15,3])
 assert (eta==pow(2,-1,p) or (qq(a)==0 and qq.derivative()(a)!=0))
 assert dd(sk)==0 and dd.derivative()(sk)!=0
 assert Fp(g5)(eta)==0 and Fp(g5).derivative()(eta)!=0
 def eval_p(f):
  def im(x):return (int(x.numerator)%p)*pow(int(x.denominator)%p,-1,p)%p
  zs={}
  for (i,j,k,l),v in f.to_dict().items():
   zs[(i,j)]=(zs.get((i,j),0)+im(v)*pow(sk,k,p)*pow(eta,l,p))%p
  d0,d1=f.degrees()[:2]
  return [Fp([zs.get((i,j),0)for i in range(d0+1)])for j in range(d1+1)]
 kl=eval_p(lc)[0]
 assert kl.degree()==0 and kl[0]!=0
 (kf,)=eval_p(K)
 assert kf.degree()==4 and kf.is_irreducible()
 assert eval_p((ym*lc)%D)[0].degree()==0 and eval_p((ym*lc)%D)[0][0]==1
 F=fq_default_ctx(modulus=kf,var='t');Z=fq_default_poly_ctx(F)
 t=F.gen()
 def fld(f):
  return sum((F(int(c))*t**i for i,c in enumerate(f.coeffs())),F(0))
 f0,f1=map(fld,eval_p(obs));assert f1!=0
 P=-f0/f1;S=F(sk)
 def val(f):return sum((F(int(c.numerator)%p)*pow(int(c.denominator)%p,-1,p)*S**j for j,c in enumerate(f.coeffs())),F(0))
 assert val(uRa)!=0 and t!=0 and S not in (0,1,2)
 def pv(f):return sum((val(a)*P**i for i,a in enumerate(f)),F(0))
 R=pv(RS)
 F1a,Ha=pv(pd0[5]),pv(pd0[6])
 assert all(pv(f)!=0 for f in pd0)
 n=2*S*(3*S*S-13*S+18)
 fac=n*F1a/((S-2)*Ha)
 U=[-P*fac,R*fac]
 assert try_clean(p,eta,F,Z,S,t,R,P,U)==('clean10',4,0)
 print('modulo',p,'host',eta,'cubic clock',sk,': full-degree t and linear product; all actual clean10 rows excluded',flush=True)
for eta in (849,216):probe(1697,eta,1054)
