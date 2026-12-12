#!/usr/bin/env python3
# Silent shared origin with one nonfixed factor: degree drop and square-rank loss.
from sympy import QQ, GF, Poly, CRootOf, symbols
from sympy.polys.rings import ring
from functools import reduce
def model(K,a):
 J,r=ring('j',K); XR,x=ring('x',K)
 t=K.quo(a,K(2)); D5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 assert D5.evaluate(x,a)==K.zero and a!=K.zero
 out=D5.exquo(x-a)
 N=sum((c*t**i[0]*x**i[0]for i,c in out.items()),XR.zero)
 N=N/N.evaluate(x,K.one);f=x*x*(2-x)
 H=(N-f).exquo(x-1)
 A,B,C,H0=(H[(i,)]for i in [3,2,1,0])
 H2=H.evaluate(x,K(2));assert H0!=K.zero and H2!=K.zero
 Ch=C/H0;K2=-H2/H0
 L=K2*r*r-(1+2*Ch)*r*(2-r)-2*(2-r)
 Zn=r;Jn=4*r*(2-r);En=-4*(Ch*r+1)*(2-r)
 w=-4*r*r*(2-r)/H0
 D=[(1+A)*w-L,L-A*w]
 Q2=4*L-2*En+Jn;Un=7*En-3*Jn-16*L;gn=20*L-8*En+3*Jn
 a0=3*En-6*L;b0=-3*Jn;c0=-6*Jn
 aa0=gn*r/2;aa1=2*D[0]-gn/2;aa2=2*D[1]
 bb0=2*r;bb1=-r-2;bb2=J.one
 aa=aa1*bb2-aa2*bb1;bb=aa0*bb2-aa2*bb0;cc=aa1*bb0-aa0*bb1
 det=a0*bb-b0*aa;PP=c0*bb-b0*cc;SS=a0*cc-c0*aa
 return J,r,L,En,Jn,Zn,D,Un,Q2,det,PP,SS,N,H0
def audit(K,a):
 J,r,L,e,j,Z,D,U,Q2,det,P,S,N,H0=model(K,a)
 W=4*r*r*(2-r);D=[q*(-H0)for q in D]
 g=det.gcd(P).gcd(S);dt=det.exquo(g);pp=P.exquo(g);ss=S.exquo(g)
 z=J.zero;t=J.one
 def add(X,Y):
  o=[z]*max(len(X),len(Y))
  for k,v in enumerate(X):o[k]+=v
  for k,v in enumerate(Y):o[k]+=v
  return o
 def scl(X,c):return [v*c for v in X]
 def mul(X,Y):
  o=[z]*(len(X)+len(Y)-1)
  for i,u in enumerate(X):
   for k,v in enumerate(Y):o[i+k]+=u*v
  return o
 Nv=[N[(i,)]*W for i in range(5)]
 ff=[z,z,2*t,-t];Q=[j,-e,L]
 R0=add(scl(ff,Q2),scl(mul([-t,t],Q),-4))
 R1=mul([2*t,-3*t,t],[-7*e*e+3*e*j+28*e*L-5*j*L-28*L*L,(7*e-3*j-16*L)*L])
 R2=mul([2*t,-3*t,t],[-7*e*j+3*j*j+16*j*L,(12*e-5*j-28*L)*L])
 W0=scl(add(mul([z,z,z,-20*t,15*t,-3*t],D),mul([14*t,-3*t,-3*t],Nv)),K(1)/12)
 C0=add(scl(mul(Nv,Nv),3*Q2*Q2),scl(mul(mul(Nv,D),R0),-3*Q2))
 C1=add(mul(mul(Nv,D),R1),scl(mul(D,W0),3*Q2*Q2))
 C2=add(mul(mul(Nv,D),R2),scl([z]+mul(D,W0),3*Q2*Q2))
 tails=[(t,z),(z,t)]
 for i in range(2,9):
  u,v=tails[-1];tails.append((-pp*v,dt*u+ss*v))
 def rem(P):
  while len(P)>2 and P[-1]==0:P=P[:-1]
  n=len(P)-1
  if n<=1:return (P[0],P[1])if n==1 else (P[0],z)
  return tuple(P[i]*dt**(n-1)+sum((P[j]*tails[j][i]*dt**(n-j)for j in range(2,n+1)),z)for i in range(2))
 def norm(P):
  u,v=rem(P)
  return u*u*dt+u*v*ss+v*v*pp
 # All three columns use the same degree cap 8 to preserve relative scales.
 def same_rem(P):
  return tuple(P[i]*dt**7+sum((P[j]*tails[j][i]*dt**(8-j)for j in range(2,len(P))),z)for i in range(2))
 X=list(map(same_rem,(C0,C1,C2)))
 (u0,u1),(v0,v1),(w0,w1)=X
 detq=v0*w1-w0*v1
 ps=[detq,u0*w1-w0*u1,v0*u1-u0*v1]
 assert all(P!=0 for P in ps)
 Ns=add(Nv,scl(mul(D,ff),-1))
 kn=add(scl(mul([-2*t,t],W0),Q2),scl(mul(Nv,mul([-t,t],add([ -7*Q2,3*Q2],Q))),K(1)/3))
 G=[L,r,r-2,j,Q2,U,det,dt,pp,dt-ss+pp,4*dt-2*ss+pp,ss*ss-4*dt*pp,
    norm(D),norm(Q),norm([-Z,t]),norm(Ns),norm(kn)]
 GG=ps[0].gcd(ps[1]).gcd(ps[2])
 for u in G:
  assert u!=0
  while True:
   z0=GG.gcd(u)
   if z0.degree()==0:break
   GG=GG.exquo(z0)
 return GG,ps

x=symbols('x');P=Poly(66*x**4-132*x**3+84*x*x-18*x+1,x);assert P.is_irreducible
F=QQ.algebraic_field(CRootOf(P.as_expr(),0))
for K,a in [(QQ,QQ(1,2)),(F,F.unit)]:
 g,cramer=audit(K,a)
 assert g.degree()==0 and [q.degree()for q in cramer]==[62,62,62]
print('Exact origin-field square rank: the compatible singular scale is excluded.',flush=True)

from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import permutations,combinations
from math import lcm
from collections import Counter
p=1697;C=fmpz_mod_poly_ctx(p);X0=C.gen();D5=C([-1,20,-120,300,-330,132]);rs=D5.roots();assert sorted((int(a),m)for a,m in rs)==[(216,1),(337,1),(849,1),(1361,1),(1482,1)]
roots=sorted((a for a,m in rs),key=int)
def lift(F,Z,P):return Z([F(int(a))for a in P.coeffs()])
def det(A,z):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*v*det([r[:i]+r[i+1:]for r in A[1:]],z)for i,v in enumerate(A[0])),z)
def step(F,Z,N,D,S,L,x8,x9,mixed,kind):
 X=Z.gen();zero=Z(0)
 f=lambda x:x*x*(2-x)
 W0=lambda x,v:(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)/12
 B=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v/5]
 gg=lambda x,v:[(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 donors=[(F(1),F(1)),(F(2),F(-4)),(F(2),F(0)),(S,f(S)),(L,f(L))]
 cols=[B(a,v)for a,v in donors]
 M=[[c[i]for c in cols]+[F(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  cand=[k for k in range(i,5) if M[k][i]!=0]
  assert cand
  k=cand[0];M[i],M[k]=M[k],M[i]
  M[i]=[v/M[i][i]for v in M[i]]
  for k in range(5):
   if k!=i:M[k]=[a-M[k][i]*b for a,b in zip(M[k],M[i])]
 Mi=[r[5:]for r in M]
 dot=lambda a,b:sum((u*v for u,v in zip(a,b)),zero)
 row=lambda ff:[sum((ff(a,b)*Mi[i][j]for i,(a,b) in enumerate(donors)),F(0))for j in range(5)]
 targets=[lambda x,v:x**5,lambda x,v:x*x*v,W0]
 scalar=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
 co=[row(ff)for ff in targets];drv=row(lambda x,v:(x-1)*v)
 assert D(x8)!=0 and D(x9)!=0
 V8=N(x8)/D(x8);V9=N(x9)/D(x9)
 pair=[(x8,V8),(x9,V9)]
 def ddrv(x,v):
  d=(x-1)*v-dot(drv,B(x,v))[0]
  assert d==F(5)*(x-2)*(v-f(x))/4
  return d
 ds=[ddrv(x,v)for x,v in pair]
 if mixed:assert ds[0]==0
 anchors=[F(1),F(2),S,L];Vas=[F(1),F(-4),f(S),f(L)]
 def lag(Y):
  tot=zero
  for a,b in zip(anchors,Y):
   out=Z(b)
   for u in anchors:
    if u!=a:out=out*(X-u)/(a-u)
   tot=tot+out
  return tot
 G3=lag([(a-2)*W0(a,b)/b for a,b in zip(anchors,Vas)])
 K=(x8-2)*W0(x8,V8)-V8*G3(x8)
 assert K!=0
 base=[];more=[];E8=[];R9=[]
 def ap(h):
  c=h(X,Z(0));v=h(X,Z(1))-c
  return D*c+N*v
 for ff,sf,cf,L0 in zip(targets,scalar,co,[-1,3,0]):
  P0=lag([(dot(cf,gg(a,b))[0]-sf(a)-L0*W0(a,b))/b for a,b in zip(anchors,Vas)])
  slope=(dot(cf,gg(x8,V8))[0]-sf(x8)-L0*W0(x8,V8)-V8*P0(x8))/K
  if mixed and ff is not W0:assert slope==0
  res=lambda x,v:dot(cf,gg(x,v))-sf(x)-L0*W0(x,v)-v*P0-slope*((x-2)*W0(x,v)-v*G3)
  R9.append(dot(cf,gg(x9,V9))[0]-sf(x9)-L0*W0(x9,V9)-V9*P0(x9)-slope*((x9-2)*W0(x9,V9)-V9*G3(x9)))
  base.append(ap(res)*D)
  more.append([ff(a,b)-dot(cf,B(a,b))[0]-(L0+slope*(X-2))*d for (a,b),d in zip(pair,ds)])
  E8.append(more[-1][0](x9))
 if mixed:
  assert E8[0]!=0
  tau=-R9[0]/E8[0];assert all(a+tau*b==0 for a,b in zip(R9,E8))
 else:assert all(a==0 for a in R9)
 r0=lag([F(1),F(-4),f(S),f(L)])
 r1=lag([F(0),F(0),-W0(S,f(S))/f(S),-W0(L,f(L))/f(L)])
 r2=lag([F(0),F(0),-S*W0(S,f(S))/f(S),-L*W0(L,f(L))/f(L)])
 def linear_row(x,v):
  w=W0(x,v)
  return v*r1(x)+w,v*r2(x)+x*w,v*(v-r0(x))
 a1,b1,c1=linear_row(x8,V8);a2,b2,c2=linear_row(x9,V9)
 assert a1*b2-b1*a2!=0
 den=a1*b2-b1*a2; q0=(c1*b2-b1*c2)/den;q1=(a1*c2-c1*a2)/den
 R=r0+q0*r1+q1*r2;q=q0+q1*X
 assert all(v*v-v*R(x)==q(x)*W0(x,v) for x,v in pair)
 def rank2(a):
  return any(x[0](a)*y[1](a)-x[1](a)*y[0](a)!=0 for x,y in combinations(more,2))
 assert rank2(F(2))
 assert rank2(x8) and (x9==0 or rank2(x9))
 assert q(2)!=0
 base.append(N*(N-D*R)-q*D*ap(W0));more.append([-q*d for d in ds])
 chart=(X-1)*(X-S)*(X-L)*(X-x8)*(X-x9)
 mats=[[d]+v for d,v in zip(base,more)]
 polys=[]
 for A in combinations(mats,3):
  g,r=divmod(det(A,zero),chart*(X if kind==2 and mixed else 1));assert r==0;polys.append(g)
 gg=polys[0]
 for g in polys[1:]:gg=gg.gcd(g)
 assert max(q.degree()for q in polys)==(3 if kind==2 and mixed else 4) and gg.degree()==0

for a in roots:
 t=a/2;P=D5//(X0-a);N=P.compose(t*X0)/P(t)
 for b in roots:
  if b!=a:
   y=b/t;assert y*y-10*y+20!=0
 f=X0*X0*(2-X0)
 H=(N-f)//(X0-1)
 delta=-H[3];assert delta!=0
 D=1+delta*(X0-1)
 H2=H-delta*f;assert H2.degree()==2 and H2.gcd(H2.derivative()).degree()==0
 assert H2.gcd(X0*(X0-1)*(X0-2)*D).degree()==0
 J=H2[2];e=-H2[1]/J;j=H2[0]/J;q2=4-2*e+j
 gamma=20-8*e+3*j
 w=(4*D(2)-gamma*J/2)/(2*delta)-4
 s=(-6*j-(3*e-6)*w)/(2*(3*e-6)-3*j);pi=2*s+w
 T=X0*X0-s*X0+pi;assert T.gcd(T.derivative()).degree()==0 and T.gcd(X0*(X0-1)*(X0-2)*D*N*H2).degree()==0
 F=fq_default_ctx(p,2,var='k');Z=fq_default_poly_ctx(F)
 n,dn,h,qq=[lift(F,Z,P)for P in [N,D,H2,T]]
 (S,_),(L,_)=h.roots();(x8,_),(x9,_)=qq.roots()
 step(F,Z,n,dn,S,L,x8,x9,False,4)
print('Five genuine harmonic leading-degree drops: all original tenth ranks and regular minors pass.',flush=True)
