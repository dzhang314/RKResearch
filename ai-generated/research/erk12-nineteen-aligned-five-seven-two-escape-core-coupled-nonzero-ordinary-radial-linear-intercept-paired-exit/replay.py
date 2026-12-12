#!/usr/bin/env python3
# Exact scale field, paired paid-frame reconstruction, and two finite good-place checks.
from flint import fmpz_mod_poly_ctx
iv=lambda a:pow(int(a)%P,-1,P); n=lambda a:int(a)%P
f=lambda x:x*x*(2-x)
wh=lambda x:x*x*(x-1)*(3*x-7)*iv(3)
def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
def gg(x,v):return [(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
def lag(nodes,vals):
 v=zero
 for a,z in zip(nodes,vals):
  p=C(z)
  for u in nodes:
   if u!=a:p=p*(X-u)*iv(a-u)
  v+=p
 return v
def setup(S):
 J=(X-1)*(X-2)*(X-S)
 ps=[(1,1),(2,-4),(2,0),(S,n(f(S))),(S,0)]
 hh=[0,0,n(-4*iv(3)),n(wh(S)),n(-S**3*(3*S*S-15*S+20)*iv(12))]
 bs=[beta(*p)for p in ps]
 M=[[n(b[i]) for b in bs]+[int(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]); M[i],M[k]=M[k],M[i]
  M[i]=[n(a*iv(M[i][i]))for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[n(a-M[k][i]*b)for a,b in zip(M[k],M[i])]
 M=[row[5:] for row in M]
 interp=lambda L:[n(sum(L[i]*M[i][j]for i in range(5)))for j in range(5)]
 dot=lambda a,b:sum(u*v for u,v in zip(a,b))
 dp=interp([(a-1)*b for a,b in ps])
 W=lambda x,v:dot(dp,gg(x,v))
 ev=lambda A,x: A(x) if isinstance(A,type(X)) else n(A)
 assert all(n(W(*p))==w for p,w in zip(ps,hh))
 co=[interp([a**5 for a,b in ps]),interp([a*a*b for a,b in ps]),interp(hh)]
 sf=[lambda x:x**6*iv(6),lambda x:0*x,lambda x:0*x]
 F=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 Lv=[]; Pv=[]; A=[]; B=[]
 for i in range(3):
  I=lambda x,v:dot(co[i],gg(x,v))
  L0=[-1,3,0][i];LS=n((I(S,0)-sf[i](S))*iv(hh[-1]))
  L=L0+(LS-L0)*(X-2)*iv(S-2)
  m=[1,2,S]; av=[1,-4,n(f(S))]; wv=[hh[0],hh[1],hh[3]]
  V=lag(m,[n((I(a,b)-sf[i](a)-L(a)*w0)*iv(b))for a,b,w0 in zip(m,av,wv)])
  cs=lambda x,v:I(x,v)-sf[i](x)-W(x,v)*L-v*V
  a=cs(X,0);b=cs(X,1)-a
  A.append(a);B.append(b);Lv.append(L);Pv.append(V)
 assert 6*A[0]+A[1]-A[2]==0 and 6*B[0]+B[1]-B[2]==J
 R0=lag([0,1,2,S],[0,1,-4,n(f(S))])
 R1=lag([0,1,2,S],[0,0,0,n(3*S*wh(S)*iv(2*f(S)))])
 Delta=lambda x,v:(x-1)*v-dot(dp,beta(x,v))
 def E(i,x,v,z): return F[i](x,v)-dot(co[i],beta(x,v))-ev(Lv[i],z)*Delta(x,v)
 return J,W,Lv,Pv,A,B,R0,R1,Delta,E

from sympy import symbols, Poly, resultant
T0,S0,Z0=symbols('t s X')
DS=132*Z0**5-330*Z0**4+300*Z0**3-120*Z0**2+20*Z0-1
A0=DS.subs(Z0,2*T0); B0=DS.subs(Z0,T0)
d0=3*A0*S0**2+9*A0*S0-4*A0-16*B0
f0=16*DS.subs(Z0,T0*S0)-A0*S0**3*(3*S0**2-15*S0+20)
u=Poly(A0-2*B0,T0); v=Poly(13*A0-8*B0,T0)
assert u.gcd(Poly(f0.subs(S0,-4),T0)).degree()==0
assert v.gcd(Poly(f0.subs(S0,-5),T0)).degree()==0
rr=Poly(resultant(d0,f0,S0),T0)
assert rr.degree()==35 and u.degree()==v.degree()==5
Q=rr.exquo(u*v).primitive()[1]
assert Q.degree()==25
F151=fmpz_mod_poly_ctx(151)
bq=F151([int(Q.nth(i)) for i in range(26)])
assert bq.degree()==25 and bq.is_irreducible()

P=1609
C=fmpz_mod_poly_ctx(P); X=C.gen(); zero=C(0)
D5=C([-1,20,-120,300,-330,132])
bq=C([int(Q.nth(i)) for i in range(26)])
t=1168
assert bq.degree()==25 and bq(t)==0 and bq.derivative()(t)!=0 and t!=0
a=n(D5(2*t)); b=n(D5(t))
assert a!=0
d=3*a*X**2+9*a*X-4*a-16*b
ff=16*D5.compose(t*X)-a*X**3*(3*X**2-15*X+20)
rem=ff%d
assert rem.degree()==1 and n(rem[1])!=0
S=n(-rem[0]*iv(rem[1])); rho=n((3+S)*iv(4))
assert S==591 and rho==953 and d(S)==ff(S)==0
assert S not in (0,1,2) and rho not in (0,1,2,S)
assert n(f(S))!=0 and n(3*S*S-15*S+20)!=0
print('Linear-intercept M3 paired scale: exact degrees 5 / 5 / 25, irreducibility at 151, simple place (1609,1168,591).')

J,W,Lv,Pv,AA,BB,R0,R1,Delta,E=setup(S)
M=2*iv(3)+(X-2)*(2*a+4*b)*iv(3*a)
D=X-rho
WV=W(X,1)-W(X,0)
assert WV==X**2-(11+5*S)*iv(4)*X+7*iv(6)+5*S*iv(2)
assert M(0)!=0 and M+X*WV==(X-2)*(X-S)*D
PP=-4*X*D5.compose(t*X)*iv(3*a)
N,rem=divmod(PP-X*W(X,0),(X-2)*(X-S))
assert rem==0 and N.degree()==4 and N(0)==0 and N(1)==D(1) and n(N(rho))==879
Wn=D*W(X,0)+N*WV
def det(A):
 return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3]) for i in range(3))

Pq=[]
for ai,bi in zip(AA,BB):
 y,rem=divmod(D*ai+N*bi,X*J)
 assert rem==0 and y.degree()<=3
 Pq.append(y)
mat=[[n(pp[j]) for j in range(4)] for pp in (N//X,Pq[0],Pq[1])]
a0,a1,a2,a3=[n((-1)**i*det([r[:i]+r[i+1:] for r in mat])) for i in range(4)]
delta=n(a1*a1-a0*a2)
assert delta==258
ss=n((a1*a2-a0*a3)*iv(delta)); pi=n((a2*a2-a1*a3)*iv(delta))
T=X*X-ss*X+pi
cut=X*X*(X-1)
cc,rc=divmod(N*N-N*D*R0,cut)
kk,rk=divmod(N*D*R1-3*X*D*Wn*iv(2),cut)
assert rc==rk==0 and cc.degree()<=5 and kk.degree()<=5
c0,c1=cc%T,kk%T
assert n(c0[0]*c1[1]-c0[1]*c1[0])==959
print('Linear-intercept M3 paired distinct later clocks: pole read 879, secant minor 258, square determinant 959 at the good place.')

cut=X*X*(X-1)*(X-2)**2*(X-S)**2
gcd=zero
dd=D*Delta(X,0)+N*(Delta(X,1)-Delta(X,0))
for i in range(3):
 ee=D*E(i,X,0,X)+N*(E(i,X,1,X)-E(i,X,0,X))
 assert ee.degree()<=6 and dd.degree()<=5
 poly=N*(X-2)*(X-S)*ee+X*AA[i]*dd
 assert poly.degree()<=12
 q,rem=divmod(poly,cut)
 assert rem==0 and q.degree()==5
 gcd=gcd.gcd(q)
assert gcd.degree()==0
print('Linear-intercept M3 paired equal later clock: three exact full degree-five constraints have constant gcd.')
