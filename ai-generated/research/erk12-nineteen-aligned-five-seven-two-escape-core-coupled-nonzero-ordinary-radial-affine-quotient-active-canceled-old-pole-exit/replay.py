#!/usr/bin/env python3
# Exact characteristic-zero proof and degree/guard transfer in README.
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from collections import Counter
from sympy import Poly, QQ, symbols
ts,xs=symbols('t x')
d5=132*xs**5-330*xs**4+300*xs**3-120*xs**2+20*xs-1
AA0=d5.subs(xs,2*ts);BB0=d5.subs(xs,ts)
old2=16*BB0-11*AA0
num=-16*d5.subs(xs,ts*xs)+AA0*xs**3*(3*xs**2-15*xs+20)
assert Poly(old2,ts,domain=QQ).gcd(Poly(num.diff(xs).subs(xs,2),ts,domain=QQ)).degree()==0
Qold1=Poly(AA0-2*BB0,ts,domain=QQ)
C13=fmpz_mod_poly_ctx(13)
r13=C13([int(Qold1.nth(i))for i in range(6)])
assert r13.degree()==5 and r13.is_irreducible()
p=193; C=fmpz_mod_poly_ctx(p); X0=C.gen(); D5=C([-1,20,-120,300,-330,132])
t=35; host=1; fixed=C([int(Qold1.nth(i))for i in range(6)])
assert fixed.degree()==5 and fixed(t)==0 and fixed.derivative()(t)!=0
assert D5(t*2)!=0
print('Active affine old poles: exact double-pole gcd at two and irreducible scale field at one.')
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


A=D5(t*2); PP=lift(D5.compose(t*X0)/A)*(-F(4)/3)
G,rem=divmod(12*PP+X**3*(3*X*X-15*X+20),-3*(X-2)*(X-host))
assert rem==0 and G.degree()==3 and G(0)!=0
H=G-f(X); assert H.degree()==3
rs=H.roots();assert len(rs)==3 and all(m==1 for r,m in rs)
B=F(host); roots=[r for r,m in rs]; assert len(set(map(str,roots)))==3 and all(r not in (0,1,2)for r in roots)
bad=[]; count=Counter()
def comp(U,A,B):return sum((U[i]*B**i*A**(U.degree()-i) for i in range(U.degree()+1)),zero)
for S,L in permutations(roots,2):
 e=S+L;j=S*L;Q=(X-S)*(X-L);U=7*e-3*j-16; q2=Q(2)
 assert U!=0 and q2!=0 and j!=0
 RR=f(X)+2*X*(X-1)*(X-2-U)/U; q=6*q2*X/U
 Ebase=G*G-G*RR-q*W(X,G)
 # G(0) is not the actual origin value, so no zero factor.
 cut=Z(1)
 for r in (S,L):
  if r!=B:cut*=X-r
 E,rem=divmod(Ebase,cut)
 assert rem==0 and E.degree()==6-cut.degree()
 A=(3*e-6)*X-3*j; Nb=3*j*(X-2)
 MP=comp(E,A,Nb)
 both=E.gcd(MP)
 K0,K1,AA,BB,EE,GG=old(S,L)
 K=K0+G*K1
 Dp=-X*(X-2)**2*(G-f(X))/6
 if both.degree()>0:
  md=max(K.degree(),Dp.degree())
  Term=sum(((K*Dp[jd]-Dp*K[jd])*X**(jd-1-i)*Nb**i*A**(md-1-i)
       for jd in range(1,md+1) for i in range(jd)),zero)
  both=both.gcd(Term)
 if both.degree()>0:bad.append(('distinct regular',str(S),str(L),str(both)))
 if MP(B)==0:
  count['mixed']+=1
  assert A(B)!=0
  z=Nb(B)/A(B)
  vh=2*q(B)/3
  assert vh!=1
  Dhost=-(vh-1)/6; Khost=K0(B)+vh*K1(B)
  if Dhost*K(z)==Khost*Dp(z):bad.append(('distinct mixed',str(S),str(L),str(z),str(vh)))
 fre=G-f(X); dt=5*(X-2)*fre/4
 sqcut=(X-1)*(X-2)**2
 for r in (S,L):
  if r!=B:sqcut*=(X-r)**2
 Urows=[]
 for i in range(3):
  RN=AA[i]+G*BB[i]
  B0=EE[i]+G*GG[i]
  val=(X-B)*(K*B0-(X-2)*RN*dt)+5*fre*(BB[i]*K-RN*K1)
  d0,r=divmod(val,sqcut); assert r==0 and d0.degree()<=12-sqcut.degree();Urows.append(d0)
 gc=Urows[0].gcd(Urows[1]).gcd(Urows[2])
 if gc.degree()>0:bad.append(('same offhost',str(S),str(L),str(gc)))
 count[(int(B in (S,L)),tuple(x.degree()for x in Urows))]+=1
assert not bad,bad
assert count=={(0,(5,5,5)):6,'mixed':2}
print('Active affine canceled host one: all six distinct frames excluded, including two live mixed residue cases.')
