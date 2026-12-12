#!/usr/bin/env python3
# Original clean7 / two nonzero raw clocks / radial marker forward exclusion.
import sympy as sp
S,x,r,h=sp.symbols("S x r h")
Q=sp.Rational
sig=[1,2,2,S,S];f=lambda x:x*x*(2-x)
V=[1,-4,0,f(S),0]
T=3*S*S-15*S+20
W=[0,0,-Q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*T/12]
base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+Q(1,5)*(x-1)*v])
rhs=lambda x,v:sp.Matrix([Q(1,2)*(x*x-v),Q(1,3)*(x**3-v),Q(1,4)*(x**4+(x-2)*v),(1-x)*v,Q(1,5)*(x**5+v*(x*x+x-3))])
M=sp.Matrix.hstack(*(base(a,b)for a,b in zip(sig,V)));Mi=M.inv()
wc=sp.Matrix([[(a-1)*b for a,b in zip(sig,V)]])*Mi
Wb=lambda a,b:sp.factor((wc*rhs(a,b))[0])
U=(x-1)*(x-2)*(x-S);U_r=U.subs(x,r)
R=x*((S-4)*x*x+6*x-2*S)/(2-S)+h*U
Rr=R.subs(x,r)
raw=[sp.S.One,sp.Integer(2),S]
def lag(zs,vs):return sp.factor(sum(v*sp.prod((x-b)/(a-b)for b in zs if b!=a)for a,v in zip(zs,vs)))

FF=[]
for F,model in [([a**5 for a in sig],x**6/6),([a*a*b for a,b in zip(sig,V)],sp.S.Zero),(W,sp.S.Zero)]:
 c=sp.Matrix([F])*Mi
 adv=lambda a,b:sp.factor((c*rhs(a,b))[0])
 L2=(adv(2,0)-model.subs(x,2))/W[2];LS=(adv(S,0)-model.subs(x,S))/W[4]
 L=sp.factor(((S-x)*L2+(x-2)*LS)/(S-2))
 G=sp.factor(adv(x,R)-model-Wb(x,R)*L)
 PF=lag(raw,[sp.cancel(G.subs(x,a)/R.subs(x,a))for a in raw])
 D0=sp.factor((G-R*PF)/U)
 FF.append(D0)

M4=sp.Matrix([[sp.expand(v).coeff(x,i)for i in range(4)]for v in [R]+FF])

from flint import fmpq_mpoly_ctx,fmpq
ctx=fmpq_mpoly_ctx.get(('S','t','h'));S1,t1,h1=ctx.gens()
from itertools import combinations
A=M4[[0,1,2],:]
K=[sp.factor((-1)**i*A[:,[j for j in range(4)if j!=i]].det())for i in range(4)]
den=sp.lcm_list([sp.fraction(v)[1]for v in K]);K=[sp.cancel(v*den)for v in K]
assert all(sp.degree(v,x)<=3 for v in [R]+FF)
assert sp.rem((S*(S-1)*(S-2)*(3*S*S-15*S+20))**8,den,S)==0
assert sp.cancel(K[3]/(S**3*h**2*(S-2)*(3*S*S-13*S+18))).is_Rational
assert sp.cancel(K[3]/(S**3*h**2*(S-2)*(3*S*S-13*S+18)))!=0
delta=sp.factor(K[1]**2-K[0]*K[2]);sn=sp.factor(K[1]*K[2]-K[0]*K[3]);pn=sp.factor(K[2]**2-K[1]*K[3])
g=sp.gcd_list([delta,sn,pn]);delta,sn,pn=[sp.cancel(v/g)for v in (delta,sn,pn)]
assert sp.cancel(g/(S**3*h**2*(S-2))).is_Rational
assert [(sp.degree(v,S),sp.degree(v,h))for v in (delta,sn,pn)]==[(6,2),(7,2),(7,2)]
t=sp.symbols("t")
D5=lambda x:sum(c*x**i for i,c in enumerate([-1,20,-120,300,-330,132]))
k=-3*D5(2*t)/4
wb=Wb(x,0); wv=sp.cancel(Wb(x,1)-wb)
H=(D5(t)+k*wv.subs(x,1))/(S-1)
Lmk=sp.factor((D5(t*S)-k*wb.subs(x,S))/(S-2))
F=sp.factor(D5(t*x)-k*wb-H*(x-2)*(x-S)*R)
A,c=sp.div(F,U,x)
assert sp.cancel(c- (x-1)*(x-2)*Lmk/(S-1))==0
E=sp.Poly(A,x)
assert E.degree()==2
P=[sp.factor(sp.cancel(E.nth(0)*delta-E.nth(2)*pn).as_numer_denom()[0]),
   sp.factor(sp.cancel(E.nth(1)*delta+E.nth(2)*sn).as_numer_denom()[0])]
def fl(v):return ctx.from_dict({a:fmpq(int(c.p),int(c.q))for a,c in sp.Poly(v,S,t,h,domain=sp.QQ).terms()})
def fs(v):return [(q.degrees(),len(q.to_dict()),m)for q,m in v.factor()[1]]
C0,C1=map(fl,P);LB=fl(Lmk)
assert C0.degrees()==(9,5,2) and C1.degrees()==(8,5,2) and LB.degrees()==(4,5,0)
J=C0.resultant(C1,'h')
assert J.degrees()==(32,20,0)


from itertools import combinations
def tenth(ss,tt,hh,r0,z0,F,Z):
 X=Z.gen()
 zn=Z(0)
 nn=F(0)
 tnorm=3*ss*ss-15*ss+20
 assert tnorm!=0 and ss not in (0,1,2)
 f=lambda x:x*x*(2-x)
 head=X*((ss-4)*X*X+6*X-2*ss)/(2-ss)+hh*(X-1)*(X-2)*(X-ss)
 assert all(head(u)!=0 for u in (1,2,ss,r0,z0))
 Wp=lambda x:(12*x*x-(15*ss+33)*x+30*ss+14)/12
 W0=lambda x:x*x*(-15*ss*x*x+60*ss*x-60*ss+12*x**3-45*x*x+40*x)/12
 Wb=lambda x,v:W0(x)+v*Wp(x)
 BB=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v/5]
 gb=lambda x,v:[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 old=((F(1),F(1)),(F(2),F(-4)),(F(2),F(0)),(ss,f(ss)),(ss,F(0)))
 vals=[BB(u,v)for u,v in old]
 A=[[c[i] for c in vals]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  j=next(j for j in range(i,5)if A[j][i]!=0)
  A[i],A[j]=A[j],A[i]
  A[i]=[v/A[i][i]for v in A[i]]
  for j in range(5):
   if j!=i:A[j]=[a-A[j][i]*b for a,b in zip(A[j],A[i])]
 MI=[a[5:]for a in A]
 assert all(sum((MI[i][k]*vals[j][k]for k in range(5)),nn)==F(i==j)for i in range(5)for j in range(5))
 def dot(a,b):return sum((i*j for i,j in zip(a,b)),zn)
 def interp(F0):return [sum((F0(u,v)*MI[i][j]for i,(u,v)in enumerate(old)),nn)for j in range(5)]
 drv=lambda x,v:(x-1)*v
 gw=interp(drv)
 assert dot(gw,gb(X,head))==Wb(X,head) and dot(gw,gb(X,zn))==W0(X)
 targets=(lambda x,v:x**5,lambda x,v:x*x*v,Wb)
 pure=(lambda x:x**6/6,lambda x:0*x,lambda x:0*x)
 pp=[];ll=[];co=[]
 for targ,spm in zip(targets,pure):
  c=interp(targ);co.append(c)
  assert all(dot(c,B)==Z(targ(u,v))for B,(u,v)in zip(vals,old))
  J=lambda x,v:dot(c,gb(x,v))
  L2=(J(F(2),nn)[0]-spm(F(2)))/W0(F(2))
  Ls=(J(ss,nn)[0]-spm(ss))/W0(ss)
  L=((ss-X)*L2+(X-2)*Ls)/(ss-2)
  donors=(F(1),F(2),ss,r0)
  P=zn
  for u in donors:
   v=head(u)
   r=(J(u,v)[0]-spm(u)-Wb(u,v)*L(u))/v
   for w in donors:
    if u!=w:r=r*(X-w)/(u-w)
   P+=r
  assert P.degree()<=3
  v=head(z0)
  assert J(z0,v)==Z(spm(z0)+v*P(z0)+Wb(z0,v)*L(z0))
  pp.append(P);ll.append(L)
 DZ=Z([-1,20,-120,300,-330,132])
 kk=-3*DZ(2*tt)/4
 assert kk!=0 and tt!=0
 mag=(DZ(tt)+kk*Wp(F(1)))/(ss-1)
 Mmark=mag*(X-2)*(X-ss)-kk*Wp(X)
 assert DZ(tt*ss)==kk*W0(ss)
 EC=[]
 for node in (r0,z0):
  Vn=head(node)
  assert DZ(tt*node)==Vn*Mmark(node)+kk*Wb(node,Vn)
  du=drv(node,Vn)-dot(gw,BB(node,Vn))[0]
  assert du==-5*node*(node-1)*(node-2)*(node-ss)
  EC.append([FF(node,Vn)-dot(c,BB(node,Vn))-L*du for FF,c,L in zip(targets,co,ll)]+[Z(kk*du)])
 EA,EB=EC
 assert all((EA[i]*EB[j]-EA[j]*EB[i]).degree()<=1 for i,j in combinations(range(4),2))
 for rawstate in (False,True):
  V=head if rawstate else zn
  W=Wb(X,V)
  base=[dot(c,gb(X,V))-spr(X)-V*P-W*L for c,spr,P,L in zip(co,pure,pp,ll)]
  base.append(V*Mmark+kk*W-DZ(tt*X))
  cut=(X-1)*(X-2)*(X-ss)*(X-r0)*(X-z0)if rawstate else (X-2)*(X-ss)
  assert all(pol%cut==0 for pol in base)
  minors=[]
  for i,j,k in combinations(range(4),3):
   n=(base[i]*(EA[j]*EB[k]-EA[k]*EB[j])-base[j]*(EA[i]*EB[k]-EA[k]*EB[i])
      +base[k]*(EA[i]*EB[j]-EA[j]*EB[i]))
   g,rem=divmod(n,cut)
   assert rem==0
   minors.append(g)
  gcd=minors[0]
  for pol in minors[1:]:gcd=gcd.gcd(pol)
  assert [v.degree()for v in minors]==([2,1,1,1]if rawstate else [5,4,4,4])
  assert gcd.degree()==0


Hscale=LB.resultant(J,'t')
assert Hscale.degrees()==(215,0,0)
fac=Hscale.factor()[1]
parts=[p for p,m in fac if p.degrees()[0]in(43,60)]
assert sorted(p.degrees()[0]for p in parts)==[43,60]
extra=[(str(p),m)for p,m in fac if p.degrees()[0]not in (43,60)]
assert dict(extra)=={'S':30,'S - 1':20,'S - 2':28,'S - 4':2,'3*S^2 + 3*S + 2':1,
                     '3*S^2 - 15*S + 20':5,'3*S^2 - 13*S + 16':10}
assert all(sp.discriminant(v,S)<0 for v in (3*S*S+3*S+2,3*S*S-15*S+20,3*S*S-13*S+16))
B4=LB.compose(ctx.constant(4),t1,h1);J4=J.compose(ctx.constant(4),t1,h1)
assert B4.degrees()==(0,4,0) and J4.degrees()==(0,19,0) and B4.gcd(J4)==1
print('Exact secant projection: two quadratics, degree-215 scale; guarded 43 and 60 blocks, S=4 exact exclusion.',flush=True)

Ds=fl(delta);Sn=fl(sn);Pn=fl(pn)
virtual=C0.resultant(Ds,'h')
Vproj=LB.resultant(virtual,'t')
assert virtual.degrees()==(27,10,0) and Vproj.degrees()==(170,0,0)
assert all((Vproj%p==0)==(p.degrees()[0]==60)for p in parts)

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
prime=1609
assert all(prime%d!=0 for d in range(2,41))
U0=fmpz_mod_poly_ctx(prime)
def mv(v):return int(v.numerator)*pow(int(v.denominator),-1,prime)%prime
def up(v):return U0([mv(v.to_dict().get((i,0,0),fmpq(0)))for i in range(v.degrees()[0]+1)])
allp=up(parts[0]*parts[1])
assert allp.degree()==103 and allp.gcd(allp.derivative()).degree()==0 and allp(0)!=0
counts={}
for factor in parts:
 df=factor.degrees()[0]
 fp=up(factor)
 assert fp.degree()==df
 for fi,m in fp.factor()[1]:
  assert m==1
  if df==43:
   F=fq_default_ctx(prime,2*fi.degree(),var='u')
   Z=fq_default_poly_ctx(F)
   ssroots=Z([F(int(v))for v in fi.coeffs()]).roots()
   assert len(ssroots)==fi.degree() and all(m==1 for _,m in ssroots)
   ss=ssroots[0][0]
  else:
   F=fq_default_ctx(modulus=fi,var='u',check_modulus=False)
   Z=fq_default_poly_ctx(F);ss=F.gen()
  X=Z.gen()
  assert ss not in (0,1,2,4) and Z([F(int(v))for v in fi.coeffs()])(ss)==0
  def at(p,ax,tt=None,hh=None):
   q=[F(0)]*(p.degrees()[ax]+1)
   for (a,b,c),co in p.to_dict().items():
    q[(a,b,c)[ax]]+=F(mv(co))*ss**a*(F(1)if tt is None else tt**b)*(F(1)if hh is None else hh**c)
   return Z(q)
  BB,JJ=at(LB,1),at(J,1);g0=BB.gcd(JJ).monic()
  assert BB.degree()==5 and g0.degree()==1
  tt=-g0[0]
  assert tt!=0
  pp0,pp1=[at(v,2,tt)for v in (C0,C1)];gh=pp0.gcd(pp1).monic()
  assert pp0.degree()==pp1.degree()==2 and gh.degree()==1
  hh=-gh[0]
  def sc(p):
   # Evaluate every active axis; compare a direct monomial expansion with the h-polynomial evaluation.
   direct=sum((F(mv(co))*ss**a*tt**b*hh**c for (a,b,c),co in p.to_dict().items()),F(0))
   assert direct==at(p,2,tt)(hh)
   return direct
  de,su,pr=map(sc,(Ds,Sn,Pn))
  counts.setdefault(df,[]).append(fi.degree())
  if df==60:
   assert BB.derivative()(tt)!=0 and BB.gcd(at(virtual,1)).monic()==g0
   assert pp0.derivative()(hh)!=0 and pp0.gcd(at(Ds,2,tt)).monic()==gh and de==0
   continue
  assert hh!=0 and de!=0
  hull=X*X-su/de*X+pr/de
  rs=hull.roots()
  assert len(rs)==2 and all(m==1 for _,m in rs)
  a,b=[v for v,m in rs]
  assert a not in (0,1,2,ss) and b not in (0,1,2,ss,a)
  tenth(ss,tt,hh,a,b,F,Z)
  tenth(ss,tt,hh,b,a,F,Z)
assert {d:sorted(v)for d,v in counts.items()}=={43:[1,2,7,7,26],60:[2,4,6,14,16,18]}
print('All 60 secant-singular slots are exact characteristic-zero virtual witnesses by two unique lifts.',flush=True)
print('All 43 regular slots, both raw orders: actual tenth minors have unit first leaders (raw 2, clean 5) and constant gcds.',flush=True)
