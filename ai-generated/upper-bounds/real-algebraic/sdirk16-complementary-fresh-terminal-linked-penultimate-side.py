#!/usr/bin/env python3
"""Exact complementary linked fresh terminal and a side-old penultimate."""
assert __debug__
from pathlib import Path
from runpy import run_path


def symbolic_guards():
 from sympy import Poly, Rational, cancel, div, expand, integrate, symbols
 a,r,x,y,z,T,al,be,c,d=symbols("a r X y z T alpha beta c d")
 b=4-a;s=(a*b-2)/2
 K=-x*x/2+2*x-1;J=lambda P:integrate(P,x)
 f=J(K)-K
 L=(5-x)*s-2*(x-1);Qp=(x-1)*(x-b);Q=(x-a)*Qp
 assert expand(Q-3*s*f-L*K)==0
 assert expand(-2*L.subs(x,b)-(a**3-3*a*a-6*a+14))==0
 Ly=L.subs(x,y);hy=(5-y)/2
 Kya=cancel((K.subs(x,y)-K.subs(x,a))/(y-a))
 n=Ly*Kya-Qp.subs(x,y)
 assert expand(K.subs(x,a)-s)==0 and expand(n-s*(5-y)*Kya)==0
 CA=hy*(x*(4-a-y)+a*y-2)-2*(y-1)
 CB=hy*(a*y*(4-x)-2*(a+y-x))-2*(y-1)*(a+y-x)
 M0=(x-a)*hy*(b-y)
 assert expand(CA-(M0+Ly))==0
 assert expand(CB-(a*M0+Ly*(a+y-x)))==0
 assert all(Poly(P,a,y).degree(a)<=1 and Poly(P,a,y).degree(y)<=2 for P in (CA,CB))
 m=symbols("m0:8")
 def moment(P,j=0):return sum(v*m[i+j] for (i,),v in Poly(P,x).terms())
 q0,q1,q2,q3=[moment(Q,j)for j in range(4)]
 L0=x*(q2-T*q1)-(q3-T*q2);B=q2-T*q1+x*(T*q0-q1)
 A=Qp*(CA*L0+CB*B)
 A=Poly(moment((x-T)*(J(A)-A)),a,y,T)
 assert (A.degree(a),A.degree(y),A.degree(T))==(4,2,2)
 D=q2-(y+z)*q1+y*z*q0;N=q3-(y+z)*q2+y*z*q1
 assert all(Poly(P.subs(z,(3*y-1)/2),a,y).degree(a)<=2 for P in (D,N))
 assert expand((c+d)*(c+d*b)-(c*c+(1+b)*c*d+b*d*d))==0
 # Complementary B_R and s U_R are independent of r; this holds for the
 # sealed linear terminal basis and arbitrary quartic coefficients alike.
 sp=(r-2)/2;Q1=x*x-4*x+r;Q=(x-1)*Q1;L=(5-x)*sp-2*(x-1)
 def model(P):
  F=div(P,Q,x)[1]+P.subs(x,1)*Q1
  U,V=div(expand(K*F-sp*P),Q,x)
  assert V==0 and r not in U.free_symbols
  B=cancel((L*U-F)/sp)
  assert r not in B.free_symbols
  return Poly(B,x),Poly(U,x)
 for j in range(5):
  B,U=model(x**j)
  assert B.degree()<=2 and U.degree()<=1
 BX,UX=model(J(x*K))
 assert expand(BX.as_expr()+x-Rational(1,4))==0 and expand(3*UX.as_expr()-(1-3*x)/4)==0
 BF,_=model(J(al*(x-y)*K+be*f))
 assert expand(BF.as_expr().subs(x,y)-(al+3*be)/4)==0
 print("Exact side endpoint normalization, degree caps, interchange norm, and old model checks.",flush=True)


symbolic_guards()
p=Path(__file__).resolve().parent
provider=run_path(str(p/"sdirk16-affine-linked-terminal-one-old-a-exclusion.py"))
u,_,Ball,linked=provider["setup"](3584)
one,zero,peval,sep,margin,cover,tighten,hull,M,mu,add,mul,sub,scale,quo,xap,xmul=(
 u[k]for k in ("one","zero","peval","sep","margin","cover","tighten","hull","M","mu",
               "add","mul","sub","scale","quo","xap","xmul"))
B0=[u[k]for k in ("R0","R1","R2")]
models=[linked["b_and_u"]([[v]for v in R])for R in B0]
models=[([c[0]for c in B],[c[0]for c in U])for B,U in models]
Y=[zero,one];Z=[-one/2,3*one/2];Del=sub(Z,Y);SUM=add(Y,Z);YZ=mul(Y,Z)
nu=sub(Del,[2*one])
K=[-one,2*one,-one/2];f=mu(K)
def ev(P,X):
 v=[P[-1]]
 for c in P[-2::-1]:v=add(mul(v,X),[c])
 return v
def xm(A,j=0):
 return add(*(scale(v,M([zero]*(i+j)+[one]))for i,v in enumerate(A)))
def xm_mu(A,j=0):
 B=xap([[zero]]+[scale(v,one/(i+1))for i,v in enumerate(A)],[scale(v,-1)for v in A])
 return xm(B,j)
def syl(A,B):
 n,m=len(A)-1,len(B)-1
 return linked["numeric_det"]([[zero]*i+P[::-1]+[zero]*(k-i-1)for P,k in ((A,m),(B,n))for i in range(k)])
def Arows(a):
 b=4-a;r=a*b
 s=(r-2)/2
 Qp=[b,-(1+b),one];Q=mul(Qp,[-a,one])
 L=[5*s+2,-s-2];Ly,Lz=ev(L,Y),ev(L,Z)
 Fy,Fz=ev(f,Y),ev(f,Z)
 q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
 D=add([q2],scale(SUM,-q1),scale(YZ,q0))
 N=add([q3],scale(SUM,-q2),scale(YZ,q1))
 Ry,Rz=sub([q2],scale(Y,q1)),sub([q2],scale(Z,q1))
 Py,Pz=sub([q1],scale(Y,q0)),sub([q1],scale(Z,q0))
 AD=add(mul(mul(Ly,ev(K,Z)),Ry),scale(mul(Fy,Rz),3*s))
 AN=add(mul(mul(Ly,ev(K,Z)),Py),scale(mul(Fy,Pz),3*s))
 V=sub(mul(D,AD),mul(N,AN))
 A=quo(sub(mul(Ly,Fz),mul(Lz,Fy)),Del)
 B=quo(sub(mul(Y,mul(Ly,Fz)),mul(Z,mul(Lz,Fy))),Del)
 Mg=scale(add(scale(YZ,L[1]),scale(SUM,L[0])),f[3])
 A=sub(A,mul(Mg,SUM))
 B=sub(B,mul(Mg,YZ))
 assert all(t.contains0()for t in A[3:]+B[3:])
 A,B=A[:3],B[:3]
 WD=add(scale(A,q2),scale(B,-q1),scale(Mg,q3))
 WN=add(scale(A,q1),scale(B,-q0),scale(Mg,q2))
 W=sub(mul(D,WD),mul(N,WN))
 gg=[]
 for BR,UR in models:
  LR=add([BR[1]],scale(SUM,BR[2]))
  TR=add(scale(ev(UR,Z),3),mul(nu,ev(BR,Y)))
  gg.append(add(mul(LR,V),mul(TR,W)))
 G=add(*(mul(g,k)for g,k in zip(gg,(mul(D,D),mul(D,N),mul(N,N)))))
 assert len(G)==12
 bt=sub(scale(D,q2),scale(N,q1));ell=sub(scale(N,q0),scale(D,q1))
 L0=[sub(scale(N,q2),scale(D,q3)),bt];btb=[bt,ell]
 hy=[5*one/2,-one/2]
 CA=[add(mul(hy,[-2*one,a]),[2*one,-2*one]),mul(hy,[b,-one])]
 CB=[add(mul(hy,[-2*a,4*a-2]),mul([2*one,-2*one],[a,one])),
     add(mul(hy,[2*one,-a]),[-2*one,2*one])]
 Lf=xmul([[v]for v in Qp],xap(xmul(CA,L0),xmul(CB,btb)))
 E=sub(mul(D,xm_mu(Lf,1)),mul(N,xm_mu(Lf,0)))
 assert len(E)==7
 return G,E,D,N,V,W
def interpolate(deg,fn):
 r0=-255*one/64;h=one/8
 dif=[fn(r0+j*h)for j in range(deg+1)]
 out=[zero];q=[one]
 for j in range(deg+1):
  out=add(out,scale(q,dif[0]))
  if j<deg:
   dif=[(b-a)/(j+1)for a,b in zip(dif,dif[1:])]
   q=mul(q,[-(r0+j*h)/h,one/h])
 return out
def pval(a):
 A,B,*_=Arows(a)
 return syl(A,B)
def nval(a):
 _,_,A,B,*_=Arows(a)
 return syl(A,B)
U=interpolate(148,pval);N=interpolate(8,nval)
sep(U[-1]);sep(N[-1])
for _ in range(6):U=quo(U,N)
assert len(U)==101
Jg=[14*one,-6*one,-3*one,one]
sep(syl(Jg,[c*i for i,c in enumerate(Jg)if i]));sep(syl(Jg,N))
U=quo(U,Jg)
assert len(U)==98
print("scalar graph and simple old-first ghost factor, retained old degree",len(U)-1,flush=True)
def roots(P,k):
 sep(P[-1]);return [tighten(P,x)or x for x in cover(P,k)]
oldboxes=roots(U,144)
def third(a,y,D,N,V,W):
 R=[d*D*D+b*D*N+c*N*N for d,b,c in zip(*B0)]
 BR,UR=linked["b_and_u"]([[v]for v in R])
 BR,UR=([c[0]for c in P]for P in (BR,UR))
 z=(3*y-1)/2
 LR=BR[1]+BR[2]*(y+z)
 TR=3*peval(UR,z)+(z-y-2)*peval(BR,y)
 old_b=4-a
 def norm(alpha,beta):
  ff=add(scale(mul([-y,one],K),alpha),scale(f,beta))
  jff=mu(ff)
  other=old_b
  Q=[other,-(1+other),one]
  out=sub(scale(jff,peval(BR,y)),scale(R,(alpha+3*beta)/4))
  for j in range(len(out)-1,1,-1):
   v=out[j]
   out[j-2]-=Q[0]*v;out[j-1]-=Q[1]*v
   out[j]=zero
  c,d=out[:2]
  return c*c+(1+other)*c*d+other*d*d
 return norm(W,-V),norm(LR,TR)
counts=[0,0]
margs=[]
for a in oldboxes:
 G,E,D,N,V,W=Arows(a)
 for y in roots(E,130):
  counts[0]+=1
  if not peval(G,y).contains0():continue
  counts[1]+=1
  D0,N0,V0,W0=[peval(P,y)for P in (D,N,V,W)]
  cut,normalized=third(a,y,D0,N0,V0,W0)
  margs.append(max(margin(cut),margin(normalized)))
assert len(oldboxes)==47 and counts==[242,47] and len(margs)==47
assert min(margs)>Ball.unit//(1<<40)
print("Complementary linked non-old terminal / side penultimate: degree 97, 47 old boxes,",
      "242 first boxes, 47 matched and strictly cut by the chronological norm (>2^-40).",flush=True)
