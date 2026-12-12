import sympy as sp

S,x,r,v=sp.symbols("S x r v")
q=sp.Rational
X=[1,2,2,S,S]
V=[1,-4,0,S*S*(2-S),0]
W=[0,0,-q(4,3),S*S*(S-1)*(3*S-7)/3,-S**3*(3*S*S-15*S+20)/12]
base=lambda x,v:sp.Matrix([x,x*x,x**3,v,x**4+q(1,5)*(x-1)*v])
rhs=lambda x,v:sp.Matrix([q(1,2)*(x*x-v),q(1,3)*(x**3-v),q(1,4)*(x**4+(x-2)*v),
                           (1-x)*v,q(1,5)*(x**5+v*(x*x+x-3))])
M=sp.Matrix.hstack(*(base(a,b)for a,b in zip(X,V)))
assert sp.factor(M.det())==-8*S**3*(S-2)**3*(S-1)/5
Mi=M.inv()
wc=sp.Matrix([[(a-1)*b for a,b in zip(X,V)]])*Mi
w=lambda a,b:sp.factor((wc*rhs(a,b))[0])
FA=[];FB=[];DD=[]
for f,ff,model in [([a**5 for a in X],r**5,x**6/6),
                   ([a*a*b for a,b in zip(X,V)],r*r*v,sp.S.Zero),
                   (W,w(r,v),sp.S.Zero)]:
 c=sp.Matrix([f])*Mi
 adv=lambda a,b:sp.factor((c*rhs(a,b))[0])
 L2=(adv(2,0)-model.subs(x,2))/W[2]
 LS=(adv(S,0)-model.subs(x,S))/W[4]
 L=((S-x)*L2+(x-2)*LS)/(S-2)
 E=sp.factor(ff-(c*base(r,v))[0]-((r-1)*v-(wc*base(r,v))[0])*L)
 C0=sp.factor(adv(x,0)-model-w(x,0)*L)
 assert all(sp.cancel(E.subs(r,z))==0 for z in (2,S))
 FA.append(sp.factor(E.subs(v,0)))
 FB.append(sp.factor(sp.diff(E,v)))
 DD.append(sp.factor(C0/(x*x*(x-S)*(x-2))))



y=sp.symbols('y');T=3*S*S-15*S+20;Xi=9*S**3-39*S*S+50*S-12
G=lambda u:(-9*S**3+21*S*S+8*S-20)*u+(6*S*S-18*S+8)*u*u+18*S**3-66*S*S+60*S
B=-3*S*S+2*S*y+11*S-5*y-10
H=12*y**3-(15*S+45)*y*y+(60*S+40)*y-60*S
c=sp.Matrix([[a**5 for a in X]])*Mi
adv=lambda a,b:sp.factor((c*rhs(a,b))[0])
L2=(adv(2,0)-q(2)**6/6)/W[2]
LS=(adv(S,0)-S**6/6)/W[4]
L=((S-y)*L2+(y-2)*LS)/(S-2)
rr=lambda a,b:adv(a,b)-a**6/6-w(a,b)*L.subs(y,a)
zv=[(q(1),q(1)),(q(2),q(-4)),(S,S*S*(2-S)),(q(0),q(1))]
G0=sum(rr(z,a)/a*sp.prod((y-r0)/(z-r0) for r0,_ in zv if r0!=z)for z,a in zv)
Uraw=sp.factor(sp.diff(rr(y,v),v)-G0)
assert sp.cancel(Uraw+y*(y-S)*(y-2)*Xi/(12*T))==0
assert sp.cancel(rr(y,0)-y*y*(y-S)*(y-2)*G(y)/(12*T))==0
assert sp.cancel((y-1)*v-(wc*base(y,v))[0]+5*y*(y-1)*(y-2)*(y-S))==0
E=sp.factor(FA[0].subs({r:y,x:y})+v*FB[0].subs({r:y,x:y}))
assert sp.cancel(E+y*(y-1)*(y-2)*(y-S)*S*B/T)==0
assert sp.expand(sp.rem(G(y),Xi,S)-2*(y-1)*((3*S*S-9*S+4)*y-(6*S*S-20*S+12)))==0
assert sp.cancel(sp.diff(w(y,v),v).subs(y,1)-(15*S-7)/12)==0
print('true raw and paired clean first rows reproduced')

# Generic exact local identities for projection divisibility.
t,eta=sp.symbols('t eta')
p0,p1,p2,p3,p4=sp.symbols('p0 p1 p2 p3 p4')
P=lambda a:sum(pc*a**i for i,pc in enumerate((p0,p1,p2,p3,p4)))
def divide(f,g,a):
 h,r=sp.div(sp.expand(f),g,a)
 assert r==0
 return h
K=divide(8*P(t*S)-S*S*T*P(2*t),S-2,S)
D0=8*P(t)-(15*S-7)*P(2*t)
ell=S*(t-eta)*D0*B-5*(S-1)*Xi*P(2*t)*(t*y-eta)
RR=8*S*B*P(t*y)+y*P(2*t)*(S*B*H-5*(y-2)*(y-S)*G(y))
R1=divide(divide(RR,y-2,y)-S*B.subs(y,S)*K,y-S,y)
J1=sp.expand(RR.subs(y,1))
assert sp.expand(ell.subs(y,1)-(t-eta)*J1)==0
assert sp.expand(J1.subs(S,1)-5*K.subs(S,1))==0
assert sp.degree(R1,S)<=5 and sp.degree(R1,t)==4 and sp.degree(R1,y)==3
assert sp.degree(K,S)==3 and sp.degree(K,t)==4
assert sp.degree(ell,S)==4 and sp.degree(ell,t)==5 and sp.degree(ell,y)==1
assert sp.degree(J1,S)==3 and sp.degree(J1,t)==4
assert sp.expand(16*sp.expand(K).coeff(t,4)+640*p4*S*S*(S-4))==0
assert sp.degree(RR,S)<=3  # exact cancellation at the escaping S root
assert sp.expand(ell).coeff(S,4)==sp.expand(45*t*P(2*t)*(1-y))
assert sp.expand(K.subs(t,0)+p0*(S-1)*(3*S*S-6*S-4))==0
f=3*S*S-6*S-4
e0=sp.expand(ell.subs(t,0))
assert sp.gcd(sp.Poly(e0.coeff(y,1),S),sp.Poly(f,S)).degree()==0
assert sp.rem(e0.subs(y,2-S),f,S)==0
assert sp.rem(R1.subs({t:0,y:2-S}),f,S)==0
def along(F,n,S1,S2,y1=y,y2=0):
 # Taylor coefficient of F(t,S=1+S1*t+S2*t^2,y=y1+y2*t).
 z={t:0,S:1,y:y1}
 if n==0: return sp.cancel(F.subs(z,simultaneous=True))
 if n==1: return sp.cancel((F.diff(t)+S1*F.diff(S)+y2*F.diff(y)).subs(z,simultaneous=True))
 assert n==2 and y2==0
 return sp.cancel((F.diff(t,2)/2+S1*F.diff(t,S)+S1**2*F.diff(S,2)/2+S2*F.diff(S)).subs(z,simultaneous=True))
s1=-8*p1/(7*p0);s2=-8*(3*p0*p2-2*p1**2)/(7*p0**2)
assert all(along(K,n,s1,s2)==0 for n in range(3))
assert along(ell,0,s1,s2)==0
assert sp.cancel(along(ell,1,s1,s2)-192*eta*p1*(y-1)/7)==0
assert sp.cancel(along(ell,2,s1,s2,1)-704*p1*p1*eta/(49*p0))==0
assert along(R1,0,s1,s2,1)==0
assert along(R1,1,s1,s2,1,-11*p1/(21*p0))==0
print('projection factors, degrees, local t=0 contacts and y=1 identity: exact')

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx
import sys
from flint import fq_default_ctx,fq_default_poly_ctx
from collections import Counter
from itertools import permutations
from math import prod
ST=Counter(); BAD=[]
p=1697
Fp=fmpz_mod_poly_ctx(p);g5=Fp([-1,20,-120,300,-330,132]);labs=sorted(int(x)for x,m in g5.roots()if m==1)
assert labs==[216,337,849,1361,1482]
C=fmpz_mod_mpoly_ctx.get(('t','S','z'),modulus=p)
t,S,z=C.gens()
def div(f,g):
 a,b=divmod(f,g)[0],divmod(f,g)[1];assert b==0,(f,g,b);return a
for eta in labs:
 P0,e=divmod(g5,Fp([-eta,1]));pc=list(map(int,P0.coeffs()))
 assert e==0 and len(pc)==5 and all(pc[i]!=0 for i in (0,1,4)) and eta!=0
 # Guards on the three finite K-branches over each exact P(2t)-root.
 fdiv=lambda a,b: int(a)*pow(int(b)%p,-1,p)%p
 pr=[a for a in labs if a!=eta]
 for a in pr:
  tt=fdiv(a,2)
  assert tt not in (0,eta) and P0(tt)!=0
  for b in pr:
   if a==b: continue
   zz=fdiv(b,tt)
   assert zz not in (0,2)
   yy=fdiv(3*zz*zz-11*zz+10,2*zz-5)
   assert yy not in (2,zz)
   ST['P2 contact guards']+=1
 P=lambda x:sum((c*x**i for i,c in enumerate(pc)),C.constant(0))
 T=lambda X:3*X**2-15*X+20
 G=(-9*S**3+21*S*S+8*S-20)*z+(6*S*S-18*S+8)*z*z+18*S**3-66*S*S+60*S
 H=12*z**3-(15*S+45)*z*z+(60*S+40)*z-60*S
 Xi=9*S**3-39*S*S+50*S-12
 B=-3*S*S+2*S*z+11*S-5*z-10
 K=div(8*P(t*S)-S*S*T(S)*P(2*t),S-2)
 D0=8*P(t)-(15*S-7)*P(2*t)
 lin=S*(t-eta)*D0*B-5*(S-1)*Xi*P(2*t)*(t*z-eta)
 R=8*S*B*P(t*z)+z*P(2*t)*(S*B*H-5*(z-2)*(z-S)*G)
 R0=div(R,z-2)
 RR=div(R0-S*B.compose(t,S,S)*K,z-S)
 RS=lin.resultant(RR,'z')
 RT=K.resultant(RS,'S')
 L=sum((int(v)*t**i for (i,j,k),v in K.to_dict().items()if j==3),C.constant(0)); K1=div(K.compose(t,C.constant(1),z),t)
 cut=t**7*L**3*P(2*t)**3*K1**3

 Z0=div(RT,cut); assert Z0.degrees()[0]==81
 pol=lambda q:Fp([int(q.to_dict().get((i,0,0),0))for i in range(q.degrees()[0]+1)])
 J1=div(lin.compose(t,S,C.constant(1)),t-eta)
 J0=div(K.resultant(J1,'S'),t**2*K1)
 Zun=div(Z0,J0)
 assert L.degrees()[0]==4 and K1.degrees()[0]==3 and J0.degrees()[0]==19 and Zun.degrees()[0]==62
 assert RT.degrees()[0]==121 and RS.degrees()==(19,17,0)
 denoms=[pol(q) for q in (t,L,P(2*t),K1,J0,Zun)]
 assert all(f.gcd(f.derivative()).degree()==0 for f in denoms)
 assert all(f.gcd(g).degree()==0 for i,f in enumerate(denoms)for g in denoms[i+1:])
 for pp,tag in ((L,'L'),(K1,'K1'),(J0,'J0'),(Zun,'ordinary')):
  f=pol(pp); assert f.gcd(f.derivative()).degree()==0
  for factor,mul in f.factor()[1]:
   Fq=fq_default_ctx(modulus=factor,var='j');Z=fq_default_poly_ctx(Fq);u=Fq.gen()
   eva=lambda f1:Z([sum((Fq(int(v))*u**i for (i,j0,k),v in f1.to_dict().items()if j0==j),Fq(0))for j in range(f1.degrees()[1]+1)])
   A=eva(K); B1=eva(RS); g=A.gcd(B1)
   ST[tag,A.degree(),B1.degree(),g.degree()]+=factor.degree()
   if tag not in ('ordinary','J0'):
    if tag=='L' and g.degree()!=0:BAD.append((eta,'L case',factor.degree(),g.degree()))
    if tag=='K1':
     assert A.derivative()(1)!=0
     if g.degree()!=1 or g(1)!=0: BAD.append((eta,'K1 case',factor.degree(),g.degree()))
    continue
   if g.degree()!=1:BAD.append((eta,'S gcd',factor.degree(),g.degree()));continue
   s0=-g[0]/g[1]
   evz=lambda f1:Z([sum((Fq(int(v))*u**i*s0**j for (i,j,k),v in f1.to_dict().items()if k==k0),Fq(0))for k0 in range(f1.degrees()[2]+1)])
   L1=evz(lin); Z1=evz(RR); g=L1.gcd(Z1)
   ST['ordinary y',L1.degree(),Z1.degree(),g.degree()]+=factor.degree()
   if g.degree()!=1:BAD.append((eta,'y gcd',factor.degree(),g.degree()));continue
   y0=-g[0]/g[1]
   if tag=='J0':
    assert y0==1 and s0 not in [0,1,2]
    assert A.gcd(eva(J1))==A.gcd(B1)
    ST['structural y=1']+=factor.degree();continue
   if y0 in [0,1,2,s0] or s0 in [0,1,2] or u*y0==Fq(eta):BAD.append((eta,'ordinary old label',factor.degree(),str(s0),str(y0)));continue
   ST['ordinary fresh']+=factor.degree()
   x=u; z0=y0; W=Fq
   y=Z.gen()
   pv=lambda y:sum((W(int(c))*y**j for j,c in enumerate(pc)),W(0))
   if pv(2*x)==0:BAD.append((eta,'clean marker scale',fac.degree()));continue
   iv=lambda v:pow(int(v)%p,-1,p)
   X=list(map(W,[1,2,2]))+[s0,s0]
   Va=[W(1),W(-4),W(0),s0*s0*(2-s0),W(0)]
   Wa=[W(0),W(0),W(-4)*iv(3),s0*s0*(s0-1)*(3*s0-7)*iv(3),-s0**3*T(s0)*iv(12)]
   B=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
   g=lambda x,v:[(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
   dot=lambda a,b:sum((x*y for x,y in zip(a,b)),W(0))
   M=[list(r0)for r0 in zip(*(B(u,v)for u,v in zip(X,Va)))]
   M0=[v+[W(int(i==j))for j in range(5)]for i,v in enumerate(M)]
   for i in range(5):
    k=next(j for j in range(i,5)if M0[j][i]!=0)
    M0[i],M0[k]=M0[k],M0[i]
    d=M0[i][i];M0[i]=[a/d for a in M0[i]]
    for j in range(5):
     if i!=j:M0[j]=[a-M0[j][i]*b for a,b in zip(M0[j],M0[i])]
   MI=[v[5:]for v in M0]
   fit=lambda q0:[sum((q0[i]*MI[i][j]for i in range(5)),W(0))for j in range(5)]
   U=fit([(u-1)*v for u,v in zip(X,Va)]); W00=lambda z,v:dot(U,g(z,v))
   Ls=[]; Cs=[fit([u**5 for u in X]),fit([u*u*v for u,v in zip(X,Va)]),fit(Wa)]
   sc=lambda i,x:x**6*iv(6)if i==0 else 0
   for i,cc in enumerate(Cs):
    l2=(dot(cc,g(W(2),W(0)))-sc(i,W(2)))/Wa[2]
    ls=(dot(cc,g(s0,W(0)))-sc(i,s0))/Wa[4]
    Ls.append(((s0-y)*l2+(y-2)*ls)/(s0-2))
   # Although V8 is not known, the true normalized extra column at
   # the numerical origin is homogeneous linear in V8.
   X8=W(0);V8=W(1);W8=W00(X8,V8)
   WF=lambda v:-W(2)*iv(3)*v*pv(x*v)/pv(2*x)

   Xi0=9*s0**3-39*s0*s0+50*s0-12
   T0=T(s0);h0=12*z0**3-(15*s0+45)*z0*z0+(60*s0+40)*z0-60*s0
   B0=-3*s0*s0+2*s0*z0+11*s0-5*z0-10
   if Xi0==0 or B0==0 or T0==0 or pv(2*x)==0:
    ST['arithmetic collision Xi/B/T/P2',Xi0==0,B0==0,T0==0,pv(2*x)==0]+=factor.degree();continue
   Gamma=(-9*s0**3+21*s0*s0+8*s0-20)*z0+(6*s0*s0-18*s0+8)*z0*z0+18*s0**3-66*s0*s0+60*s0
   v9=z0*Gamma/Xi0; w9=W00(z0,v9)
   if v9==0: ST['arithmetic collision V9']+=factor.degree(); continue
   tau=z0*Gamma/(12*s0*(z0-1)*B0)
   dU=(z0-1)*v9-dot(U,B(z0,v9))
   assert dU==-5*z0*(z0-1)*(z0-2)*(z0-s0)
   w10=W00(z0,W(0))+tau*dU
   assert w10==WF(z0)
   FF=lambda y:y*(132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)
   theta=W(eta)/x;mu=-W(3)*iv(2)*x*x*pv(2*x)
   zz=[W(1),W(2),s0,W(0)]; vt=[W(1),W(-4),Va[3],W(1)];wt=[W(0),W(0),Wa[3],W8]
   lag=lambda coords,vals: sum((b*prod((y-z)/(a-z)for z in coords if z!=a)for a,b in zip(coords,vals)),Z([]))
   Ma=lag(zz,[(FF(x*z)-mu*(z-theta)*w)/v for z,v,w in zip(zz,vt,wt)])
   assert FF(x*z0)==mu*(z0-theta)*w9+v9*Ma(z0)
   # Direct first grade-six equation on its raw donor and zero-origin column.
   lev=Z([Ls[0][0],Ls[0][1]])
   Vhead=lag(zz,[(dot(Cs[0],g(z,v))-sc(0,z)-lev(z)*w)/v for z,v,w in zip(zz,vt,wt)])
   assert dot(Cs[0],g(z0,v9))-sc(0,z0)-lev(z0)*w9-v9*Vhead(z0)==0
   defc=z0**5-dot(Cs[0],B(z0,v9))-lev(z0)*dU
   assert dot(Cs[0],g(z0,W(0)))-sc(0,z0)-lev(z0)*W00(z0,W(0))+tau*defc==0
   PR=W(1-eta)
   Fref=FF(1-y);F00=Fref//(y-PR);assert Fref%(y-PR)==0
   Lub=sum((Fref[i]*sum((y**(i-j-1)*iv(j+1)for j in range(i)),Z([]))for i in range(1,7)),Z([]))-(Fref-W(1))//y*iv(42)
   E4=(y-1)*(y-1+2*x)*(y-1+s0*x)*(y-1+z0*x)
   A0=y*y*(y-PR)*Lub*E4%F00;A1=y*A0%F00;A2=y*y*A0%F00
   dd0=A0[3]*A1[4]-A0[4]*A1[3]
   if dd0==0:BAD.append((eta,'Cauchy rank',fac.degree()));continue
   uu=(A0[3]*A2[4]-A0[4]*A2[3])/dd0;vv=(A1[3]*A2[4]-A1[4]*A2[3])/dd0
   U11=((1-x*y)**2-uu*(1-x*y)+vv)/(x*x)

   data=[(W(0),W(1),W8),(z0,v9,w9),(z0,W(0),w10)]
   col=[]
   for z1,v1,w1 in data:
    du=(z1-1)*v1-dot(U,B(z1,v1))
    col.append([(z1**5,z1*z1*v1,w1)[i]-dot(c0,B(z1,v1))-L*du for i,(c0,L) in enumerate(zip(Cs,Ls))]+[Z([du])])
   rhs=[dot(c0,g(y,W(0)))-sc(i,y)-L*W00(y,W(0))for i,(c0,L) in enumerate(zip(Cs,Ls))]
   rhs.append(W00(y,W(0))-WF(y))
   # Independently construct the actual full stage11 matrix.
   slots=list(zip(X,Va,Wa))+data
   I=list(zip(*(B(a,b)for a,b,_ in slots)))
   U0=[(a-1)*v for a,v,w in slots]
   fs0=[[a**5 for a,v,w in slots],[a*a*v for a,v,w in slots],[w for a,v,w in slots]]
   DM=[[Z([x0])for x0 in row]+[dd]for row,dd in zip(I,g(y,W(0)))]
   for j,(rr,L)in enumerate(zip(fs0,Ls)):
    DM.append([fa-L*u for fa,u in zip(rr,U0)]+[sc(j,y)])
   DM.append([Z([u])for u in U0]+[WF(y)])
   for j in range(5):
    i=next(k for k in range(j,5)if DM[k][j]!=0)
    DM[j],DM[i]=DM[i],DM[j];den=DM[j][j][0]
    for i in range(j+1,9):
     t0=DM[i][j]/den
     DM[i]=[u-t0*v for u,v in zip(DM[i],DM[j])]
     assert DM[i][j]==0
   for j,row in enumerate(DM[5:]):
    assert row[5:]==[c[j]for c in col]+[-rhs[j]]
   Det=Z([])
   for inds in permutations(range(4)):
    sg=(-1)**sum(a>b for i,a in enumerate(inds)for b in inds[i+1:])
    Det+=sg*prod(c[j]for c,j in zip((rhs,*col),inds))
   if U11.degree()!=2 or U11.gcd(Det).degree()!=0:BAD.append((eta,'clean11 gcd',factor.degree(), U11.gcd(Det).degree()));continue
   ST['exact paired clean11 failed']+=factor.degree()

assert not BAD and dict(ST)=={
 'P2 contact guards':60,('L',2,16,0):20,('K1',3,17,1):15,('J0',3,17,1):95,
 ('ordinary y',1,3,1):405,'structural y=1':95,('ordinary',3,17,1):310,
 'ordinary fresh':310,'exact paired clean11 failed':310},(ST,BAD)
print('degree 121: structural y=1 contact 95, leading exceptions 20, S=1 exceptions 15, ordinary lifts 310')
print('all 310 true ninth/tenth first rows, undivided marker and original clean-eleven blocks: exact')

# The Xi=0 branch starts with the undivided original first row.
Xi0=Fp([-12,50,-39,9]); assert Xi0.gcd(Xi0.derivative()).degree()==0
nx=0
for ff,m in Xi0.factor()[1]:
 assert m==1
 Kf=fq_default_ctx(modulus=ff,var='j');Rr=fq_default_poly_ctx(Kf);tt=Rr.gen();zz=Kf.gen()
 assert zz not in (0,1,2)
 ds=3*zz*zz-9*zz+4; assert ds!=0
 yy=(6*zz*zz-20*zz+12)/ds
 assert yy not in (0,1,2,zz)
 GG=(-9*zz**3+21*zz*zz+8*zz-20)*yy+(6*zz*zz-18*zz+8)*yy*yy+18*zz**3-66*zz*zz+60*zz
 BB=-3*zz*zz+2*zz*yy+11*zz-5*yy-10
 assert GG==0 and BB!=0 and T(zz)!=0
 HH=12*yy**3-(15*zz+45)*yy*yy+(60*zz+40)*yy-60*zz
 for eta in labs:
  pp=g5//Fp([-eta,1]);Pv=lambda z:sum((Kf(int(c))*z**j for j,c in enumerate(pp.coeffs())),Kf(0))
  F7=8*Pv(tt*zz)-zz*zz*T(zz)*Pv(2*tt)
  F10=8*zz*BB*Pv(tt*yy)+yy*Pv(2*tt)*(zz*BB*HH-5*(yy-2)*(yy-zz)*GG)
  assert F7.degree()==4 and F7.gcd(F10).degree()==0
  nx+=ff.degree()
assert nx==15
print('Xi=0: all 15 fixed-residue quartics excluded without using an Xi-inverted equation')
