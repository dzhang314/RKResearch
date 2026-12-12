#!/usr/bin/env python3
# Shared origin and silent literal first stage: all three fixed multipliers.
from sympy import symbols, invert, rem, diff, solve, cancel, Rational
x,e,j,r,A,q0,q1=symbols('x e j r A q0 q1')
q=q0+q1*x;Q=x*x-e*x+j;Q2=Q.subs(x,2)
f=x*x*(2-x);wh=x*x*(x-1)*(3*x-7)/3
Rq=rem(q*(3*x-7)*invert((x-2)**2,Q,x)/3,Q,x)
R=f-4*(x-1)*Q/Q2+(x-1)*(x-2)*Rq
H=cancel((f*(f-R)-q*wh)/(x*x*(x-1)*Q))
V=f+A*(x-1)*Q*(x-r)/(2-x)
E0=cancel((V-R-q*Rational(7,6)).subs(x,0))
Ed=cancel((diff(R,x)+Rational(7,6)*q1-diff(V,x)-Rational(13,12)*q0).subs(x,0))
sol=solve([E0,H.subs(x,r)],[q0,q1],simplify=False)
assert set(sol)=={q0,q1} and cancel(Ed.subs(sol))==0
W0=(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
C=V*V-V*R-q*W0
assert cancel((diff(C,x).subs(x,0)+5*q0*V.subs(x,0)/6).subs(sol))==0
print('Doubled first shared root, harmonic-first: exact differentiated origin square.',flush=True)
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
def test(F,Z,N,D,S,L,r,A):
 X=Z.gen();e=S+L;j=S*L
 gam=20-8*e+3*j
 J=A*(X-r)
 hn=2*X*D-gam*J/2
 hd=(X-2)*J
 a=hn[1]*hd[2]-hn[2]*hd[1];b=hn[0]*hd[2]-hn[2]*hd[0];c=hn[1]*hd[0]-hn[0]*hd[1]
 A0=3*e-6; B0=-3*j; C0=-6*j
 de=A0*b-B0*a
 assert de!=0
 s=(A0*c-C0*a)/de;pr=(C0*b-B0*c)/de
 Q=X*X-s*X+pr
 return Q
out=Counter()
for a in roots:
 t=a/2;P=D5//(X0-a);N=P.compose(t*X0)/P(t)
 for k,D in enumerate([C(1),2-X0,X0],1):
  H,r=divmod(N-X0*X0*(2-X0)*D,X0-1);assert r==0 and H.degree()==3 and H.gcd(H.derivative()).degree()==0
  assert H.gcd(X0*(X0-1)*(X0-2)*D).degree()==0
  d=lcm(*(q.degree()for q,m in H.factor()[1]))
  F=fq_default_ctx(p,2*d,var='k');Z=fq_default_poly_ctx(F)
  n,dn,h=[lift(F,Z,P)for P in (N,D,H)]
  rs=h.roots(); assert len(rs)==3 and all(m==1 for _,m in rs)
  nz=n.roots();assert len(nz)==4 and all(m==1 for _,m in nz)
  for (S,_),(L,_) in permutations(rs,2):
   ee=S+L;jj=S*L
   for y,m in nz:
    assert y not in (F(0),F(1),F(2),S,L)
    qy=y*y-ee*y+jj
    gamma=(5*ee*y*y-4*ee*y-6*jj*y+6*jj-4*y**3+2*y*y)/(4*y)
    assert y*(y-2)*(y-1)*qy-gamma*y*y*(2-y)!=0
   r=next(x for x,m in rs if x!=S and x!=L)
   if k!=3:
    step(F,Z,n,dn,S,L,r,F(0),True,k);out[k,'harmonic-first']+=1
   Q=test(F,Z,n,dn,S,L,r,h[3])
   assert Q.gcd(Q.derivative()).degree()==0 and Q.gcd(Z.gen()*(Z.gen()-1)*(Z.gen()-2)*(Z.gen()-S)*(Z.gen()-L)*(Z.gen()-r)*dn*n).degree()==0
   rs2=Q.roots();assert len(rs2)==2
   (x8,_),(x9,_)=rs2
   step(F,Z,n,dn,S,L,x8,x9,False,k);out[k,'ordinary']+=1
assert out=={(1,'ordinary'):30,(2,'ordinary'):30,(3,'ordinary'):30,(1,'harmonic-first'):30,(2,'harmonic-first'):30}
print('All 150 guarded original stage-ten blocks: repeated-fibre ranks and regular gcds passed.',flush=True)
