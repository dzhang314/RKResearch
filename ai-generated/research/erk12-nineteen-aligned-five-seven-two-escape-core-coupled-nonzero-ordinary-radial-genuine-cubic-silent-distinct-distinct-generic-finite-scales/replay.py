from functools import reduce
from flint import fmpz_mpoly, fmpz_mpoly_ctx
C=fmpz_mpoly_ctx.get(('t','r'),'lex')
t0,r0=C.gens()
PF=lambda a:C.constant(int(a))if not isinstance(a,fmpz_mpoly)else a
from time import monotonic
class RF:
 def __init__(self,n=0,d=1):
  if isinstance(n,RF):self.n,self.d=n.n,n.d;return
  n,d=PF(n),PF(d)
  assert d!=0
  if n==0:self.n,self.d=PF(0),PF(1);return
  g=n.gcd(d)
  n,d=n//g,d//g
  u=d.leading_coefficient()
  self.n,self.d=(n,d)if u>0 else(-n,-d)
 def __add__(self,b):
  if isinstance(b,XP):return NotImplemented
  b=RF(b)
  if self.d==b.d:return RF(self.n+b.n,self.d)
  g=self.d.gcd(b.d)
  u,v=self.d//g,b.d//g
  return RF(self.n*v+b.n*u,self.d*v)
 __radd__=__add__
 def __neg__(self):return RF(-self.n,self.d)
 def __sub__(self,b):
  if isinstance(b,XP):return NotImplemented
  return self+(-RF(b))
 def __rsub__(self,b):return RF(b)+(-self)
 def __mul__(self,b):
  if isinstance(b,XP):return NotImplemented
  b=RF(b)
  if self.n==0 or b.n==0:return RF()
  g,h=self.n.gcd(b.d),b.n.gcd(self.d)
  return RF((self.n//g)*(b.n//h),(self.d//h)*(b.d//g))
 __rmul__=__mul__
 def __truediv__(self,b):
  b=RF(b);return self*RF(b.d,b.n)
 def __rtruediv__(self,b):return RF(b)/self
 def __eq__(self,b):return not bool(self-RF(b))
 def __bool__(self):return self.n!=0
 def __pow__(self,n):
  if n<0:return RF(self.d,self.n)**(-n)
  r=RF(1);s=self
  while n:
   if n%2:r*=s
   n//=2
   if n:s*=s
  return r
 def __repr__(self):return f'RF({self.n.degrees()},{self.d.degrees()})'
class XP:
 def __init__(self,a=0):
  if isinstance(a,XP):self.a=a.a;return
  if hasattr(a,'degree') and not isinstance(a,RF): a=[a[i]for i in range(a.degree()+1)]
  elif not isinstance(a,(list,tuple)):a=[a]
  a=[RF(v)for v in a]
  while a and a[-1]==0:a.pop()
  self.a=a
 def __bool__(self):return bool(self.a)
 def degree(self):return len(self.a)-1
 def __getitem__(self,i):return self.a[i]if i<len(self.a) else RF()
 def __add__(self,b):
  b=XP(b)
  return XP([self[i]+b[i]for i in range(max(len(self.a),len(b.a)))])
 __radd__=__add__
 def __neg__(self):return XP([-a for a in self.a])
 def __sub__(self,b):return self+(-XP(b))
 def __rsub__(self,b):return XP(b)+(-self)
 def __mul__(self,b):
  b=XP(b)
  if not self or not b:return XP()
  a=[RF()for i in range(len(self.a)+len(b.a)-1)]
  for i,z in enumerate(self.a):
   for j,q in enumerate(b.a):a[i+j]+=z*q
  return XP(a)
 __rmul__=__mul__
 def __truediv__(self,b):
  d=RF(1)/b
  return XP([a*d for a in self.a])
 def __eq__(self,b):return not bool(self-XP(b))
 def __pow__(self,n):
  q=XP(1);v=self
  while n:
   if n%2:q*=v
   n//=2
   if n:v*=v
  return q
 def __call__(self,x):
  r=RF()
  for a in reversed(self.a):r=r*x+a
  return r
 def __divmod__(self,b):
  b=XP(b)
  if self.degree()<b.degree():return XP(),self
  q=[RF()for i in range(self.degree()-b.degree()+1)]
  rr=self.a[:];j=b.degree();v=RF(1)/b[j]
  for i in reversed(range(len(q))):
   q[i]=rr[i+j]*v
   for k in range(j+1):rr[i+k]-=q[i]*b[k]
  assert all(a==0 for a in rr[j:])
  return XP(q),XP(rr[:j])
 def __mod__(self,b):return divmod(self,b)[1]

start=monotonic()
def quo(a,b):
 v,r=divmod(a,b)
 assert r==0
 return v
x=XP([0,1]);t=RF(t0);r=RF(r0);guard={}
d5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
A,B=d5(2*t),d5(t)
f=lambda X:X*X*(2-X)
H0=lambda X:2+(3-40*t)*X-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*X*X-528*t**5*X**3
kap=H0(r)/(3*A*f(r))
D=-3*x+(16*B-5*A)/A+12*kap*(x-1)
m=RF(1)/3+(A+4*B)*(x-2)/(3*A)+kap*(x-1)*(x-2)
P=-4*d5(t*x)/(3*A)
f=x*x*(2-x)
H=2+(3-40*t)*x-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*x*x-528*t**5*x**3-3*A*kap*f
assert H.degree()==3
h2=H[3]
Q=quo(H,x-r)/h2
e,j=-Q[1],Q[0];Q2=Q(RF(2));xi=(e-2)/j;gamma=20-8*e+3*j
a=4*h2/A;d,d0=D[1],D[0]
zeta=-(d0+2*d+a*gamma*(xi*r-1)/4)/(a*r*(1-2*xi))
pi=a*r*(gamma/4-2*zeta)/(d-a*zeta)
chi=1-3*j/(2*pi)
ellp=Q2/(2*zeta-RF(2)*chi/3-3*e+3*j/2+RF(14)/3)
ell0=chi*ellp
T=x*x-(2+xi*pi)*x+pi
guard.update(A=A,h2=h2,Q2=Q2,lead=d-a*zeta,t=t,r=r,r2=r-2,j=j,pi=pi,ellp=ellp)
N=quo(12*P+x**3*(3*x*x-15*x+20),x-2)
assert N-f*D==(x-1)*Q*a*(x-r)
J=(x-1)*Q*a*(x-r)
KV=(14-3*x*x-3*x)/12+quo((x-1)*((3*x-7)*Q2+Q),x-2)/(3*Q2)
Mp=4*(x-1)/5-ellp*(x-2)
M0=(4*zeta/5-ell0)*(x-2)+(gamma+2-e)/5
Lc=M0-chi*Mp
Dg=3*j*T+pi*D*Lc
Cp=2*x*(x-2)+12*ellp*KV+D*Mp
Ep=4*ellp*x*x/Q2+a*(x-r)*Mp
Hg=f*Dg+pi*Lc*J;Hp=f*Cp+(x-1)*Q*Ep
LB=quo(4*ellp*x*x*D/Q2-(2*x*(x-2)+12*ellp*KV)*a*(x-r),T)
B10=3*j*Ep+pi*Lc*LB
assert B10.degree()==2
guard['B10']=B10[2]
Tm=T
# The two equations at ninth/eighth are combined in the quotient by their quadratic.
L1,L2=-3*x/2,x-2
R0=f-4*(x-1)*Q/Q2
R1=quo((x-1)*(-3*x*(3*x-7)/2+Q*(-3/Q2+(RF(15)/2+3*(4-e)/Q2)*(x-2)/Q2)),3*(x-2))
R2=(x-1)*(3*x-7+Q/Q2)/3
RR=(N*N-N*D*R0)%Tm
U=(N*D*R1+L1*D*(P*D-m*N))%Tm
V=(N*D*R2+L2*D*(P*D-m*N))%Tm
det=U[0]*V[1]-U[1]*V[0]
guard['silentP']=det
k=(RR[0]*V[1]-RR[1]*V[0])/det
u=(RR[1]*U[0]-RR[0]*U[1])/det
rr=R0+k*R1+u*R2;qq=L1*k+L2*u
def norm(p,q):
 q=q/q[2];p=p%q
 return p[0]*p[0]-q[1]*p[0]*p[1]+q[0]*p[1]*p[1]
sqs=[];sqrs=[]
for II,HH in (Dg,Hg),(Cp,Hp):
 sq=HH**2-HH*II*rr-qq*II*(P*II-m*HH)
 sm=quo(sq,(x-1)*Q*T)
 sqrs.append(sm%(B10/B10[2]))
 res=norm(sm,B10)
 sqs.append(res)

G=sqs[0].n.gcd(sqs[1].n)
fac=G.factor()

assert [(f.degrees(),e)for f,e in fac[1]]==[((1,0),1),((126,36),1)] or sorted((f.degrees(),e)for f,e in fac[1])==[((1,0),1),((126,36),1)]
assert sqs[0].n.degrees()==(153,45) and sqs[1].n.degrees()==(189,54)
Fcurve=[g0 for g0,e0 in fac[1]if g0.degrees()==(126,36)][0]
guard.update(D_at_late=norm(D,T),Q_at_late=norm(Q,T),Tl= T(RF(1)),Tr=T(RF(2)),
            discQ=Q[1]*Q[1]-4*Q[0],discT=T[1]*T[1]-4*T[0],
            Dg1=Dg(RF(1)),DgQ=norm(Dg,Q),DgT=norm(Dg,T))
assert all(q!=0 for q in guard.values())
gu=list(guard.values())+sqs+list(sqrs[0].a)
# For the square norms, only their denominators must be units on the candidate curve.
def vals_mod(poly,p,t,r):
 return sum(int(c)*pow(t,i,p)*pow(r,j,p) for (i,j),c in poly.to_dict().items())%p
def all_guards(p,t,r):
 return all(vals_mod(q.n,p,t,r)!=0 and vals_mod(q.d,p,t,r)!=0 for q in guard.values())and \
        all(vals_mod(q.d,p,t,r)!=0 for q in sqs)and vals_mod(sqrs[0][1].n,p,t,r)!=0 and vals_mod(sqrs[0][1].d,p,t,r)!=0


def coprime(*seq):
 return reduce(lambda u,v:u.gcd(v),[q.n for q in seq]).total_degree()==0
lead=d-a*zeta;ct=a*r*(gamma/4-2*zeta);Zs=zeta*(x-2)+gamma/4
assert coprime(lead,ct)
assert coprime(norm(D,Q),norm(Q,T),norm(Zs,Q))
assert coprime(Dg(RF(1)),Cp(RF(1))) and coprime(norm(Dg,Q),norm(Cp,Q))
mathP=5*e*x*x-4*e*x-6*j*x+6*j-4*x*x*x+2*x*x
mathB=xi*(2*x**4-10*x**3+18*x*x)-x**4+6*x**3-14*x*x+8*x-4
Ba=(4*x*x*(x-2)*D+a*(x-r)*mathP)%T
Bb=(j*mathB*a*(x-r)-20*x**3*(x-2)**2)%T
oldreps=norm(Ba,T).n.gcd(norm(Bb,T).n).gcd((Ba[0]*Bb[1]-Ba[1]*Bb[0]).n)
fixed=528*t**4-528*t**3+180*t*t-24*t+1
assert (t*fixed).n.gcd(oldreps).total_degree()==oldreps.total_degree()==5
assert H(RF(2))==-80*t*fixed
NP=f*Zs+x*(x-1)*Q
RRs=(NP*NP-NP*Zs*R0)%T
Us=(NP*Zs*R1+L1*Zs*(P*Zs-m*NP))%T
Vs=(NP*Zs*R2+L2*Zs*(P*Zs-m*NP))%T
ds=Us[0]*Vs[1]-Us[1]*Vs[0]
ss1=RRs[0]*Vs[1]-RRs[1]*Vs[0];ss2=RRs[1]*Us[0]-RRs[0]*Us[1]
assert ss1/ds==k and ss2/ds==u
gg=ds.n.gcd(ss1.n).gcd(ss2.n)
safe=T(RF(1)).n*norm(Q,T).n*pi.n*r.n*(r-2).n
assert all(safe%f0==0 for f0,e0 in gg.factor()[1])
leader=B10[2].n.factor()[1]
assert sorted((u0.degrees(),m0)for u0,m0 in leader)==[((4,1),1),((13,3),1)]
d4=[u0 for u0,m0 in leader if u0.degrees()==(4,1)][0]
d13=[u0 for u0,m0 in leader if u0.degrees()==(13,3)][0]
assert pi.n%d4==0 and B10[1].n.gcd(d13).total_degree()==0
xt=-B10[0]/B10[1]
for II,HH in ((Dg,Hg),(Cp,Hp)):
 a0=quo(HH**2-HH*II*rr-qq*II*(P*II-m*HH),(x-1)*Q*T)
 assert a0(xt).n.gcd(d13).total_degree()==0
print('all original unguarded exceptional branches reduce to finite projected sets; occupied leftover handled by the second-secant head')
print('two exact tenth norm numerators have bidegrees (153,45) and (189,54); gcd t times irreducible (126,36) curve')
from pathlib import Path
from hashlib import sha256
from hashlib import sha256
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import combinations
from functools import reduce
base=Path(__file__).resolve().parent.parent
old=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-same-specials-exit'/'replay.py'
assert sha256((old.parent/'SHA256SUMS').read_bytes()).hexdigest()=='77422564ef069f18b6d7b98a1703ac66cb19c727d02c3694b61a5997b0532a53'
assert sha256(old.read_bytes()).hexdigest()=='ffed87b4da536072cbc6eb654c0bdca9e7b7ffb997b7e10d3383acc75419f88d'
assert sha256((old.parent/'SHA256SUMS').read_bytes()).hexdigest()=='77422564ef069f18b6d7b98a1703ac66cb19c727d02c3694b61a5997b0532a53'
assert sha256(old.read_bytes()).hexdigest()=='ffed87b4da536072cbc6eb654c0bdca9e7b7ffb997b7e10d3383acc75419f88d'
data={}
block='from itertools import permutations\nfrom functools import reduce\n'+old.read_text().split('def f(x):',1)[1].split('def main(',1)[0]
block=block.replace('return x*x*(2-x)','def f(x):return x*x*(2-x)',1)
exec(compile(block,str(old),'exec'),data)
fit,inv,solve,det,W,f,wh=[data[n]for n in ('old','inverse','solveMat','det','W','f','wh')]
D5=lambda u:132*u**5-330*u**4+300*u**3-120*u*u+20*u-1
H0=lambda X,t:2+(3-40*t)*X-2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)*X**2-528*t**5*X**3

def test(mode,p,t0,k):
 F=fq_default_ctx(p,2,var='u');Z=fq_default_poly_ctx(F);X=Z.gen()
 data.update(F=F,Z=Z,X=X,zero=Z(0))
 t=F(t0);A,B=D5(2*t),D5(t)
 if A==0 or t==0:return None
 if mode=='quadratic':
  kap=176*t**5/A;Q=(H0(X,t)-3*A*kap*f(X)).monic()
  assert Q.degree()==2
 elif mode=='r2':
  j=F(k);kap=(-4/(A*j)+2112*t**5/A)/12
  Q=X*X-j*(20*t-2)*X+j
 else:
  r=F(k);assert r not in (F(0),F(2))
  kap=H0(r,t)/(3*A*f(r))
  H=H0(X,t)-3*A*kap*f(X)
  cd,rr=divmod(H,X-r);assert rr==0 and cd.degree()==2
  Q=cd.monic()
 H=H0(X,t)-3*A*kap*f(X);Jh,rr=divmod(4*H/A,Q);assert rr==0
 hr=Q.roots();assert len(hr)==2 and all(n==1 and x not in (F(0),F(1),F(2))for x,n in hr)
 S,L=[x for x,m in hr];j=Q[0];e=-Q[1];xi=(e-2)/j;gamma=20-8*e+3*j
 assert Q(2)!=0 and (1-2*xi)!=0
 P=-4*D5(t*X)/(3*A);m=F(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
 D=-3*X+(16*B-5*A)/A+12*kap*(X-1)
 N,re=divmod(12*P+X**3*(3*X*X-15*X+20),X-2);assert re==0 and N-f(X)*D==(X-1)*Q*Jh
 d,d0=D[1],D[0]
 if mode=='quadratic':
  a=Jh[0];zz=(d0+2*d-xi*a*gamma/4)/(a*(1-2*xi));dd=d
  cp=a*(2*zz-gamma/4)
 else:
  a=Jh[1];r=-Jh[0]/a
  zz=-(d0+2*d+a*gamma*(xi*r-1)/4)/(a*r*(1-2*xi))
  dd=d-a*zz;cp=a*r*(gamma/4-2*zz)
 pi=cp/dd
 T=X*X-(2+xi*pi)*X+pi
 assert T.gcd(X*(X-1)*(X-2)*Q*D*Jh).degree()==0
 assert X*D-Jh*(zz*(X-2)+gamma/4)==dd*T
 tr=T.roots();assert len(tr)==2 and all(n==1 for _,n in tr)
 y,z=[u for u,n in tr];vy,vz=N(y)/D(y),N(z)/D(z)
 dy,dz=5*(y-2)*(vy-f(y))/4,5*(z-2)*(vz-f(z))/4
 assert dy!=0 and dz!=0
 def interp(xs,ys):
  o=Z(0)
  for a,b in zip(xs,ys):
   q=Z(b)
   for c in xs:
    if a!=c:q=q*(X-c)/(a-c)
   o+=q
  return o
 R0=interp([F(1),F(2),S,L],[F(1),F(-4),f(S),f(L)])
 R1=interp([F(1),F(2),S,L],[F(0),F(0),3*S*wh(S)/(2*f(S)),3*L*wh(L)/(2*f(L))])
 R2=interp([F(1),F(2),S,L],[F(0),F(0),-(S-2)*wh(S)/f(S),-(L-2)*wh(L)/f(L)])
 ss=[(y,vy,W(y,vy)),(z,vz,W(z,vz))]
 qmat=[[v*R1(x)-3*x*w/2,v*R2(x)+(x-2)*w]for x,v,w in ss]
 pars=solve(qmat,[v*v-v*R0(x)for x,v,w in ss]);assert pars is not None
 k,u=pars
 Rr=R0+k*R1+u*R2;qq=-3*k*X/2+u*(X-2)
 checks=[]
 for sh in (False,True):
  s,l=(L,S)if sh else (S,L)
  K0,K1,AA,BB,EE,FF=fit(s,l)
  for rev in (False,True):
   ds=ss[::-1]if rev else ss
   v,head,_=ds[0];w,head2,_=ds[1]
   mat=[]
   for i in range(3):
    ell=(AA[i](v)+BB[i](v)*head)/(K0(v)+K1(v)*head)
    assert AA[i](w)+BB[i](w)*head2==ell*(K0(w)+K1(w)*head2)
    mat.append([BB[i]-ell*K1+ell*(X-2)**2*D/12,*[Z(EE[i](x)+FF[i](x)*h)for x,h,g in ds],
                AA[i]-ell*K0-ell*(X-2)**2*N/12])
   mat.append([(X-2)*D,*[Z(15*(x-2)*(h-f(x)))for x,h,g in ds],-(X-2)*N])
   cut=(X-1)*(X-2)**2*Q*T
   q10,rr=divmod(det(mat),cut);assert rr==0 and q10.degree()==2
   old=[F(1),S,L,y,z]
   assert all(inv([[w(xx)for w in row[:-1]]for row in mat[:3]]) is not None for xx in old)
   rs=q10
   for ids in combinations(range(4),3):
    a0=[mat[i]for i in ids]
    d0=det([a[:-1]for a in a0]);n0=det([[-a[-1],*a[1:-1]]for a in a0])
    qq0=n0*n0-d0*n0*Rr-qq*d0*(P*d0-m*n0)
    zz0,r0=divmod(qq0,cut);assert r0==0
    rs=rs.gcd(zz0)
   assert rs.degree()==1
   for q10r,mm in rs.roots():
    v10t=next((solve([[a(q10r)for a in mat[i][:-1]]for i in ids],[-mat[i][-1](q10r)for i in ids])
                  for ids in combinations(range(4),3)if inv([[a(q10r)for a in mat[i][:-1]]for i in ids]) is not None),None)
    assert inv([[a(q10r)for a in row[:-1]]for row in mat[:3]]) is not None
    assert v10t is not None and all(sum(a(q10r)*b for a,b in zip(row[:-1],v10t))+row[-1](q10r)==0 for row in mat)
    v10,t80,t90=v10t;w10=P(q10r)-m(q10r)*v10
    assert v10*v10-v10*Rr(q10r)-qq(q10r)*w10==0
    Don=ds+[(q10r,v10,w10)]
    def db(x,h):return 5*(x-2)*(h-f(x))/4
    def ext(Don):
     rows=[]
     for i in range(3):
      ell=(AA[i](v)+BB[i](v)*head)/(K0(v)+K1(v)*head)
      E=lambda x,h,w:EE[i](x)+FF[i](x)*h+(w-W(x,h)if i==2 else F(0))
      rows.append([BB[i]-ell*K1+ell*(X-2)**2*D/12,*[Z(E(*a))for a in Don],
                   AA[i]-ell*K0-ell*(X-2)**2*N/12])
     rows.append([(X-2)*D,*[Z(12*db(x,h))for x,h,w in Don],-(X-2)*N])
     return rows
    mat11=ext(Don)
    norm=[]
    for row in mat11:
     h,er0=divmod(row[0],X-2);cc,er1=divmod(row[-1],X-2)
     assert er0==er1==0
     norm.append([h,*row[1:-1],cc])
    I=det([r[:-1]for r in norm]);Vn=det([[-r[-1],*r[1:-1]]for r in norm])
    assert I.degree()==2 and Vn.degree()==5 and I.gcd(Vn).degree()==0
    oldf=(X-1)*Q*T*(X-q10r)
    q11,re=divmod(Vn*Vn-I*Vn*Rr-qq*I*(P*I-m*Vn),oldf)
    assert re==0 and q11.degree()==4 and all(I(x)!=0 for x in (F(1),S,L,y,z,q10r))
    assert len(q11.roots())==4
    assert all(e==1 for _,e in q11.roots()) and q11.gcd(I).degree()==0
    assert k!=-4
    basev=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k,-(k+4)/3),(s,f(s),wh(s)),(l,f(l),wh(l))]
    bb,gg=data['bb'],data['gg']
    MI=inv(list(map(list,zip(*[bb(x,h)for x,h,w in basev]))));assert MI is not None
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    phi=lambda x:132*(t*x)**7/7-330*(t*x)**6/6+300*(t*x)**5/5-120*(t*x)**4/4+20*(t*x)**3/3-(t*x)**2/2
    for x11,e11 in q11.roots():
     v11t=solve([[a(x11)for a in r[:-1]]for r in norm],[-r[-1](x11)for r in norm])
     assert v11t is not None and v11t[0]==Vn(x11)/I(x11)
     v11=v11t[0];t11=[(x11-2)*a for a in v11t[1:]];w11=P(x11)-m(x11)*v11
     assert w11==W(x11,v11)+sum(c*db(x,h)for c,(x,h,w) in zip(t11,Don))
     assert v11*v11-v11*Rr(x11)-qq(x11)*w11==0
     Ds=Don+[(x11,v11,w11)]
     Nods=basev+Ds;taus=[[],[],[],[],[],[],[],[t80,t90],t11]
     mat12=ext(Ds)
     gv=inv([[h*x**j for j in range(5)]+[w*x**j for j in range(3)]+[phi(x)]for x,h,w in Nods])
     assert gv is not None
     for i,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
      fit0=[sum(Tk(*a)*MI[j][h]for j,a in enumerate(basev))for h in range(5)]
      ig=lambda x,h:dot(fit0,gg(x,h))
      st=lambda x:x**7/7 if i==0 else x*0
      Dt=[Tk(*a)-dot(fit0,bb(*a[:2]))for a in Ds]
      vals=[ig(x,h)+dot(Dt,ts)-st(x)for (x,h,w),ts in zip(Nods,taus)]
      cf=[dot(z0,vals)for z0 in gv]
      pp,qq0,kk=Z(cf[:5]),Z(cf[5:8]),cf[8]
      mat12.append([ig(X,F(1))-ig(X,F(0))-pp+m*qq0,*[Z(d0)for d0 in Dt],ig(X,F(0))-st(X)-P*qq0-kk*phi(X)])
     cut=(X-2)**2*oldf*(X-x11)
     b12,e0=divmod(det([a for i,a in enumerate(mat12)if i!=4]),cut)
     assert e0==0 and b12.degree()==2
     os=(F(1),S,L,y,z,q10r,x11)
     assert all(inv([[a(x)for a in r[:-1]]for r in mat12[:5]]) is not None for x in os)
     gm=b12
     for extra in mat12[4:]:
      sr=mat12[:4]+[extra]
      ii=det([v[:-1]for v in sr]);hh=det([[-v[-1],*v[1:-1]]for v in sr])
      fs,err=divmod(hh*hh-hh*ii*Rr-qq*ii*(P*ii-m*hh),cut)
      assert err==0
      gm=gm.gcd(fs)
     assert gm.degree()==0
     checks.append((str(q10r),str(x11),str(b12.monic())))
 return (str(Q),str(T),checks)


d=Fcurve.to_dict();p,t0,r0=23,22,6
Qp=fmpz_mod_poly_ctx(p);pol=Qp([sum(int(d.get((i,j),0))*pow(t0,i,p) for i in range(127))for j in range(37)])
assert pol.degree()==36 and pol(r0)==0 and pol.derivative()(r0)!=0 and all_guards(p,t0,r0)
u0,u1=sqrs[0][0],sqrs[0][1]
qval=lambda a:vals_mod(a.n,p,t0,r0)*pow(vals_mod(a.d,p,t0,r0),-1,p)%p
assert qval(u1)!=0 and -qval(u0)*pow(qval(u1),-1,p)%p==20
obs=test('generic',p,t0,r0)
assert len(obs[2])==16 and all(rec[0]=='20'for rec in obs[2])
print('regular curve witness (23,22,6): recovered tenth residue 20; all 16 true grade-seven twelfth checks have constant gcd')
print('only finitely many exact scales in the full distinct/distinct cubic r not 2 chart; no candidate exhaustion')
