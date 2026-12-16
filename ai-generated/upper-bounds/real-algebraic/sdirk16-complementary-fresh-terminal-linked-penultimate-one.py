#!/usr/bin/env python3
"""Exact complementary linked fresh terminal and old penultimate 1."""
assert __debug__
from pathlib import Path
from runpy import run_path
from operator import mul as times, sub as minus
def symbolic_guards():
    from sympy import Poly, Matrix, cancel, div, expand, eye, diag, symbols
    y,z,i,j,vy,vz,vi,vj,qy,qz,c0,c1,g,k32,k42,k43,ci,cj,r,Ri,Rj,Pi,Pj,p= symbols(
        "y z i j vy vz vi vj qy qz c0 c1 g k32 k42 k43 ci cj r Ri Rj Pi Pj p")
    C=lambda x:c0+c1*x
    vy=g*qy/C(y)
    delta=g*qz-C(z)*vz
    k21=delta/vy
    k31=(-C(i)*vi-k32*vz)/vy
    k41=(-C(j)*vj-k42*vz-k43*vi)/vy
    S=eye(4)+Matrix([[0,0,0,0],[k21,0,0,0],[k31,k32,0,0],[k41,k42,k43,0]])
    X=diag(y,z,i,j);V=Matrix([vy,vz,vi,vj]);Q=Matrix([qy,qz,0,0])
    assert all(cancel(v)==0 for v in (S-eye(4))*V-g*Q+(c0*eye(4)+c1*X)*V)
    f=delta*(X-y*eye(4))*V-(z-y)*vz*(S-eye(4))*V
    assert cancel(f[0])==cancel(f[1])==0
    psi=Matrix.hstack(V,X*V,Q)[:3,:].det()
    assert cancel(vy*f[2]+g*psi)==0
    gains=(S-eye(4))*f
    assert cancel(gains[2])==0 and cancel(gains[3]-k43*f[2])==0
    Fi=(delta*(i-y)+(z-y)*vz*C(i))*vi/ci
    Fj=(delta*(j-y)+(z-y)*vz*C(j))*vj/cj
    W3=(S*f)[2]-ci*Pi;W4=(S*f)[3]-cj*Pj
    res3=r*(Pi-Fi)-p*Ri;res4=r*(Pj-Fj)-p*Rj
    assert cancel(r*W3+p*ci*Ri+ci*res3)==0
    assert cancel(r*W4+p*cj*Rj+cj*res4-r*k43*f[2])==0

    l0,l1,f0,f1,f2,f3=symbols("l0 l1 f0 f1 f2 f3")
    L=lambda x:l0+l1*x
    F=lambda x:f0+f1*x+f2*x*x+f3*x**3
    A,ra=div(expand(L(y)*F(z)-L(z)*F(y)),z-y,z)
    B,rb=div(expand(y*L(y)*F(z)-z*L(z)*F(y)),z-y,z)
    assert ra==rb==0
    corr=f3*(l1*y*z+l0*(y+z))
    assert Poly(A-corr*(y+z),y,z).total_degree()<=2
    assert Poly(B-corr*y*z,y,z).total_degree()<=2
    rr=symbols("r0");s0=(rr-2)/2
    y0=(5*s0+2)/(s0+2)
    assert cancel(4*(s0+2)**2*(y0*y0-4*y0+rr)-(rr**3+9*rr*rr-72*rr+84))==0
    print("Independent four-row sign and prefix-rank checks, graph syzygy, and old-first ghost identity checked.",
          flush=True)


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
Kyd=[3*one/2,-one/2]
def ev(P,X):
 v=[P[-1]]
 for c in P[-2::-1]:v=add(mul(v,X),[c])
 return v
def xm(A,j=0):
 return add(*(scale(v,M([zero]*(i+j)+[one]))for i,v in enumerate(A)))
def xm_mu(A,j=0):
 B=xap([[zero]]+[scale(v,one/(i+1))for i,v in enumerate(A)],[scale(v,-1)for v in A])
 return xm(B,j)
def sx(A,B):return [mul(v,B)for v in A]
def syl(A,B):
 n,m=len(A)-1,len(B)-1
 return linked["numeric_det"]([[zero]*i+P[::-1]+[zero]*(k-i-1)for P,k in ((A,m),(B,n))for i in range(k)])
def Arows(r):
 s=(r-2)/2
 Qp=[r,-4*one,one];Q=mul(Qp,[-one,one])
 L=[5*s+2,-s-2];Ly,Lz=ev(L,Y),ev(L,Z)
 Fy,Fz=ev(f,Y),ev(f,Z)
 q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
 D=add([q2],scale(SUM,-q1),scale(YZ,q0))
 N=add([q3],scale(SUM,-q2),scale(YZ,q1))
 O=[q2*q2-q1*q3,q0*q3-q1*q2,q1*q1-q0*q2]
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
 Ft=[sub(bt,sub(scale(D,q3),scale(N,q2))),add(bt,ell)];btb=[bt,ell]
 n=sub(mul(Ly,Kyd),ev(Qp,Y))
 Lf=xap(sx(xmul([[c]for c in Q],Ft),n),
        sx(xmul([[c]for c in Qp],xap(Ft,xmul([Y,[-one]],btb))),scale(Ly,one/2)))
 E=sub(mul(D,xm_mu(Lf,1)),mul(N,xm_mu(Lf,0)))
 assert len(E)==7
 return G,E,D,N,V,W,Ly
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
def pval(r):
 A,B,*_=Arows(r)
 return syl(A,B)
def nval(r):
 _,_,A,B,*_=Arows(r)
 return syl(A,B)
U=interpolate(85,pval);N=interpolate(4,nval)
sep(U[-1]);sep(N[-1])
for _ in range(6):U=quo(U,N)
assert len(U)==62
Jg=[84*one,-72*one,9*one,one]
sep(syl(Jg,[c*i for i,c in enumerate(Jg)if i]));sep(syl(Jg,N))
U=quo(U,Jg)
assert len(U)==59
print("scalar graph and simple old-first ghost factor, retained old degree",len(U)-1,flush=True)
def roots(P,k):
 sep(P[-1]);return [tighten(P,x)or x for x in cover(P,k)]
oldboxes=roots(U,144)
def third(r,y,D,N,V,W):
 R=[d*D*D+b*D*N+c*N*N for d,b,c in zip(*B0)]
 BR,UR=linked["b_and_u"]([[v]for v in R])
 BR,UR=([c[0]for c in P]for P in (BR,UR))
 z=(3*y-1)/2
 LR=BR[1]+BR[2]*(y+z)
 TR=3*peval(UR,z)+(z-y-2)*peval(BR,y)
 def norm(a,b):
  ff=add(scale(mul([-y,one],K),a),scale(f,b))
  jff=mu(ff)
  Q=[r,-4*one,one]
  out=sub(scale(jff,peval(BR,y)),scale(R,(a+3*b)/4))
  for j in range(len(out)-1,1,-1):
   v=out[j]
   out[j-2]-=Q[0]*v;out[j-1]-=Q[1]*v
   out[j]=zero
  c,d=out[:2]
  return c*c+4*c*d+r*d*d
 return norm(W,-V),norm(LR,TR)
counts=[0,0,0]
margs=[]
for r in oldboxes:
 if r.lo>4*Ball.unit:
  counts[0]+=1
  continue
 G,E,D,N,V,W,L=Arows(r)
 for y in roots(E,130):
  counts[1]+=1
  if not peval(G,y).contains0():continue
  counts[2]+=1
  D0,N0,V0,W0,L0=[peval(P,y)for P in (D,N,V,W,L)]
  cut,norm=third(r,y,D0,N0,V0,W0)
  margs.append(max(margin(cut),margin(norm)))
assert len(oldboxes)==30 and counts==[1,166,29] and len(margs)==29
assert min(margs)>Ball.unit//(1<<37)
print("Complementary linked non-old terminal / penultimate 1: degree 58, 30 old boxes, 1 outside r<4,",
      "166 first boxes, 29 matched and strictly cut by the chronological norm.",flush=True)
