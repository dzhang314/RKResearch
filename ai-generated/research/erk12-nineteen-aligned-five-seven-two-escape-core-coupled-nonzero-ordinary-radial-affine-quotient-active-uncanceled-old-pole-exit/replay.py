#!/usr/bin/env python3
# Independent good places for the two exact scale quintics.
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from collections import Counter
from sympy import symbols, Poly, QQ
ts,xs=symbols('t x')
Dsym=132*xs**5-330*xs**4+300*xs**3-120*xs**2+20*xs-1

def check(host,prime,t,irred):
 p=prime; C=fmpz_mod_poly_ctx(p); X0=C.gen(); D5=C([-1,20,-120,300,-330,132])

 F=fq_default_ctx(p,1,var='u'); Z=fq_default_poly_ctx(F); X=Z.gen(); zero=Z(0)
 Zx=lambda a:Z(a)
 def lift(pol):return Z([F(int(c)) for c in pol.coeffs()])
 def f(x):return x*x*(2-x)
 def wh(x):return x*x*(x-1)*(3*x-7)/3
 def W(x,V):return (-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*V)/12
 def bb(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
 def gg(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 dot=lambda a,b:sum((x*y for x,y in zip(a,b)),zero)
 def old(S,L):
  a1=F(1);a2=F(2);n=F(-4)
  nodes=[(a1,a1),(a2,n),(a2,F(0)),(S,f(S)),(L,f(L))]
  ww=[F(0),F(0),-F(4)/3,wh(S),wh(L)]
  V=[bb(*r) for r in nodes]
  M=[[a[i] for a in V]+[F(i==j)for j in range(5)]for i in range(5)]
  for i in range(5):
   k=next(k for k in range(i,5)if M[k][i]!=0); M[i],M[k]=M[k],M[i]
   us=M[i][i]; M[i]=[a/us for a in M[i]]
   for k in range(5):
    if k!=i:M[k]=[a-M[k][i]*b for a,b in zip(M[k],M[i])]
  M=[r[5:]for r in M]
  fit=lambda L:[sum((L[i]*M[i][j]for i in range(5)),F(0))for j in range(5)]
  drv=fit([(a-1)*b for a,b in nodes])
  assert dot(drv,gg(X,X))==W(X,X) and dot(drv,gg(X,X**2))==W(X,X**2)
  Dt=lambda x,v:(x-1)*v-dot(drv,bb(x,v))
  L0=[F(-1),F(3),F(0)]
  tt=[lambda x,v:x**5,lambda x,v:x*x*v,W]
  ss=[lambda x:x**6/6,lambda x:0*x,lambda x:0*x]
  Fs=[fit([a**5 for a,b in nodes]),fit([a*a*b for a,b in nodes]),fit(ww)]
  nodes=[nodes[i] for i in (0,1,3,4)];ww=[ww[i] for i in (0,1,3,4)]
  def interp(xs,ys):
   y=zero
   for a,b in zip(xs,ys):
    z=Z(b)
    for u in xs:
     if u!=a:z=z*(X-u)/(a-u)
    y+=z
   return y
  a,b,c=(X for i in range(3))
  Gs=interp([a for a,v in nodes],[(a-2)*w/v for (a,v),w in zip(nodes,ww)])
  K0=(X-2)*W(X,F(0));K1=(X-2)*(W(X,F(1))-W(X,F(0)))-Gs
  AA=[]; BB=[]; EE=[]; FF=[]
  for i in range(3):
   fi=Fs[i]
   PL=interp([a for a,v in nodes],[(dot(fi,gg(a,v))[0]-ss[i](a)-L0[i]*w)/v for (a,v),w in zip(nodes,ww)])
   base=lambda v:dot(fi,gg(X,v))-ss[i](X)-L0[i]*W(X,v)-v*PL
   fbase=lambda v:tt[i](X,v)-dot(fi,bb(X,v))-L0[i]*Dt(X,v)
   A=base(F(0));B=base(F(1))-A;E=fbase(F(0));G=fbase(F(1))-E
   AA.append(A);BB.append(B);EE.append(E);FF.append(G)
  e=EE[0]+f(X)*FF[0]
  assert e==X*(X-1)*(X-2)*(X-S)*(X-L)
  assert EE[1]+f(X)*FF[1]==-e and EE[2]+f(X)*FF[2]==0
  assert EE[0](0)+EE[1](0)==0 and FF[0](0)+FF[1](0)==2
  return K0,K1,AA,BB,EE,FF



 sc=Poly(16*Dsym.subs(xs,ts)-(5+3*host)*Dsym.subs(xs,2*ts),ts,domain=QQ)
 selfmod=fmpz_mod_poly_ctx(irred)
 red=selfmod([int(sc.nth(i))for i in range(6)])
 assert red.degree()==5 and red.is_irreducible()
 target=C([int(sc.nth(i))for i in range(6)])
 assert target.degree()==5 and target(t)==0 and target.derivative()(t)!=0
 aa=D5(2*t);bb0=D5(t);assert aa!=0 and (16*bb0-(5+3*host)*aa)==0
 P=lift(D5.compose(t*X0)/aa)*(-F(4)/3)
 NN,rem=divmod(12*P+X**3*(3*X*X-15*X+20),X-2);DD=-3*(X-host)
 assert rem==0 and NN.degree()==4 and NN(host)!=0
 Fr=NN-f(X)*DD;H,r=divmod(Fr,X-1);assert r==0 and H.degree()==3
 roots=[r for r,m in H.roots()]; assert len(roots)==3 and all(x not in (0,1,2,host)for x in roots)
 bad=[];count=Counter()
 def comp(U,A,B):return sum((U[i]*B**i*A**(U.degree()-i)for i in range(U.degree()+1)),zero)
 for S,L in permutations(roots,2):
  e=S+L;j=S*L;Q=(X-S)*(X-L);U=7*e-3*j-16; q2=Q(2)
  assert U!=0 and q2!=0 and j!=0
  RR=f(X)+2*X*(X-1)*(X-2-U)/U; q=6*q2*X/U
  Wscaled=DD*W(X,F(0))+NN*(W(X,F(1))-W(X,F(0)))
  E0=NN*NN-NN*DD*RR-q*DD*Wscaled
  E,rem=divmod(E0,(X-1)*Q);assert rem==0 and E.degree()==5
  A=(3*e-6)*X-3*j; Num=3*j*(X-2)
  M=comp(E,A,Num); ggcd=E.gcd(M)
  K0,K1,AA,BB,EE,GG=old(S,L)
  K=DD*K0+NN*K1
  Dp=-X*(X-2)**2*Fr/6
  if ggcd.degree()>0:
   md=max(K.degree(),Dp.degree())
   Term=sum(((K*Dp[jd]-Dp*K[jd])*X**(jd-1-i)*Num**i*A**(md-1-i)
             for jd in range(1,md+1)for i in range(jd)),zero)
   ggcd=ggcd.gcd(Term)
  if ggcd.degree()>0:bad.append(('distinct',str(S),str(L),str(ggcd)))
  dt=5*(X-2)*Fr/4
  sqcut=(X-1)**2*(X-2)**2*(X-S)**2*(X-L)**2*(X-host)
  er=[]
  for i in range(3):
   RN=DD*AA[i]+NN*BB[i]
   E0=DD*EE[i]+NN*GG[i]
   V=(X-host)*(K*E0-(X-2)*RN*dt)+5*Fr*(BB[i]*K-RN*K1)
   vv,rem=divmod(V,sqcut)
   assert rem==0 and vv.degree()==5
   er.append(vv)
  gc=er[0].gcd(er[1]).gcd(er[2])
  if gc.degree()>0:bad.append(('same',str(S),str(L),str(gc)))
  count['all']+=1
 assert count=={'all':6} and not bad,bad

check(0,137,117,13)
check(2,1609,718,17)
print('Active radial affine uncanceled old poles zero and two: both exact quintic fields fail all six original frames.')
