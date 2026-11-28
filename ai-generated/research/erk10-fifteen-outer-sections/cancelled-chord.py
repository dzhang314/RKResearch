#!/usr/bin/env python3
import sys,json
sys.path.insert(0,sys.argv[2])
from inverse_chart import *
from sympy import QQ,Poly,symbols,factor
from sympy.polys.fields import field
def setup_b(c,f,t,R):
 U,W,k0,l0,k1,l1,K=setup(c,[t,-c+(delta(c)-1)*t/c,1],f)
 J0,J1,J2=[a[0]for a in K]
 L=J1/t
 M=(J0+c*L/2)/t
 rho0=M/L
 taul=c*c/(2*(c*rho0-2))
 w=val(W,R)
 u=val(U,R)
 T2=add(scale(U,w),scale(W,-u))
 g1=T2[2]+R*w;g0=T2[1]+R*g1
 assert T2[0]+R*g0==0
 Tnum=mul([-f,1],[g0,g1,w])
 B=nodes([0,1,c,c/2])
 beta=moment(mul(mul(B,Tnum),[taul,-c+(delta(c)-1)*taul/c,1]))
 return beta,taul,g1*g1-4*g0*w
def model(c0):
 K,f,t,R=field('f tau R',QQ);c=K(c0)
 beta,tl,dt=setup_b(c,f,t,R)
 d=beta/R
 P=d.numer;assert P.degree(2)==1
 R1=-K(P.evaluate(2,0).as_expr())/K(P.diff(2).as_expr())
 # Change coefficient field after linear solve for R.
 q=K(R1)
 U,W,k0,l0,k1,l1,Ks=setup(c,[t,-c+(delta(c)-1)*t/c,1],f)
 wr=val(W,q);ur=val(U,q)
 L=add(U,scale(W,-ur/wr))
 T1=L[2]+q;T0=L[1]+q*T1
 T=mul([-f,1],[T0,T1,1])
 Dtail=T1*T1-4*T0
 P=[t,-c+(delta(c)-1)*t/c,1]
 BB=nodes([0,1,c]);M=mul(BB,T)
 D=delta(c);om=(D-1)/c
 E00=moment(mul(M,[0,-c,1]));E01=moment(mul(M,[1,om]))
 E11=moment(mul(M,[1,om]),1)
 Gam=q*c*(E00+t*E01)
 LF=mul(M,[-q,1])
 k=moment(LF,1)-c*moment(LF)
 l=moment(LF)-(om+2/c)*moment(LF,1)
 Ga=Gam-2*t*k
 bet1=E11-c*E01/2
 assert (q-c/2)*E00+tl*bet1==0
 J0,J1,J2=[a[0]for a in Ks]
 rho0=J0/J1+c/(2*t)
 aa=(c*rho0-2)*Ga+2*c*bet1*t
 b0=q*c*c*bet1
 pp=b0*t
 ss=c*aa/2+rho0*pp-c*b0/2
 K1=[pp*Ks[0][i]-ss*Ks[1][i]+aa*Ks[2][i]for i in range(4)]
 assert not K1[0] and not val(K1,q)
 C=k*K1[3]-l*(K1[2]+q*K1[3])
 H=ss*ss-4*pp*aa
 return q,Dtail,C,H,t,tl,ss,pp,aa
def t_coeff(x,K):
 f=K.gens[0]
 den=sum(q*f**i for (i,j,r),q in x.denom.items())
 assert all(j==r==0 for i,j,r in x.denom)
 n=x.numer.degree(1)
 Y=[K.zero]*(n+1)
 for (i,j,r),q in x.numer.items():
  assert r==0
  Y[j]+=q*f**i
 return [q/den for q in Y]
def define(c):
 K,f=field('f',QQ)
 R0,Dt,C,H,t,tl,sN,pN,D0=model(c)
 R0,Dt,C,H,tl,sN,pN,D0=map(lambda x:t_coeff(x,K),(R0,Dt,C,H,tl,sN,pN,D0))
 v=delta(c);o=(v-1)/c
 Nu=[0,c,-1];De=[1,o]
 pk=add(add(scale(mul(De,De),H[0]),scale(mul(Nu,De),H[1])),scale(mul(Nu,Nu),H[2]))
 q0=sN[0];assert q0*q0==pk[0]
 q1=pk[1]/(2*q0);q2=(pk[2]-q1*q1)/(2*q0)
 d=-(pk[3]-2*q1*q2)/(pk[4]-q2*q2)
 h=val([q0,q1,q2],d)
 assert h*h==val(pk,d)
 e=(c-d)/(1+o*d)
 tau=d*e
 p=val(pN,tau)/val(D0,tau);s=val(sN,tau)/val(D0,tau)
 w=h/(val(De,d)*val(D0,tau))
 a,b=(s+w)/2,(s-w)/2
 assert a*b==p
 Q=val(C,tau)
 return K,c,f,R0[0],Dt[0],d,e,tau,a,b,Q,tl[0]

def check():
 K,c,f,R,Dt,d,e,t,a,b,C,tl=define(F(1,2))
 # Solve exactly for every rational f on this one particular chord section,
 # not a height search. The full regular cancellation chart also has other sections.
 p=Poly(C.numer.as_expr(),symbols('f'))
 fac=p.factor_list()[1]
 assert [(u.degree(),n)for u,n in fac]==[(2,1),(3,1),(4,1),(77,1)]
 assert not p.ground_roots()
 print("first rational chord branch: exact residual numerator degree 86, factor degrees 2/3/4/77, no rational root")

def fixture():
 K,c,f,R,Dt,d,e,t,a,b,C,tl=define(F(1,2))
 u=F(2,5)
 out=[F(v.as_expr().subs(symbols("f"),u))for v in [R,Dt,d,e,t,a,b,C,tl]]
 r,disc,d,e,t,a,b,C,tl=out
 Y=[0,1,c,u,r,d,e,a,b]
 assert all(0<v<1 for v in Y[2:]) and distinct(Y)
 assert r==F(29941,68790) and t!=tl and t and a*b and C
 assert disc>0 and sqrtq(disc) is None
 U,W=outer_pencil(c,u)
 lam=-val(U,r)/val(W,r);assert lam
 X=add(U,scale(W,lam));L1=X[2]+r;L0=X[1]+r*L1
 assert not X[0]+r*L0 and disc==L1*L1-4*L0
 assert -2<L1<0 and L0>0 and 1+L1+L0>0
 print(json.dumps(dict(c=c,f=u,R=r,d=d,e=e,a=a,b=b,late_discriminant=disc,
    fully_real_in_step=True,head_root_conditions=True,
    affine_cofactor_passed=False,late_Q_split=False,tableau=False),default=str,separators=(',',':')))
if __name__=="__main__":
  if sys.argv[3:]==['--fixture']:fixture()
  else:check()
