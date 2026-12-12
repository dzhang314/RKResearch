#!/usr/bin/env python3
# Exact scale field, paired paid-frame reconstruction, and two finite good-place checks.
from flint import fmpz_mod_poly_ctx
from itertools import permutations
from collections import Counter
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


from sympy import symbols, Poly
t0,z0=symbols('t z'); d0=132*z0**5-330*z0**4+300*z0**3-120*z0**2+20*z0-1
aa=d0.subs(z0,2*t0);bb0=d0.subs(z0,t0);Q0=16*bb0-5*aa;D0=3*aa
R0=16*sum(Poly(d0,z0).nth(i)*(t0*Q0)**i*D0**(5-i)for i in range(6))-aa*Q0**3*(3*Q0*Q0-15*Q0*D0+20*D0*D0)
sc=Poly(R0,t0).exquo(Poly((Q0-D0)*(Q0-2*D0),t0)).primitive()[1]
assert sc.degree()==20 and sc.is_irreducible
m19=fmpz_mod_poly_ctx(19)
bar=m19([int(sc.nth(i))for i in range(21)])
assert bar.degree()==20 and bar.is_irreducible()
P=1609
C=fmpz_mod_poly_ctx(P); X=C.gen(); zero=C(0); D=C([-1,20,-120,300,-330,132])
pp=C([int(sc.nth(i)) for i in range(21)])
t=1263
assert pp.degree()==20 and pp(t)==0 and pp.derivative()(t)!=0
a=n(D(2*t)); b=n(D(t))
assert a!=0 and b!=0
S=n((16*b-5*a)*iv(3*a))
assert S==872 and S not in (0,1,2) and n(f(S))!=0
assert n(16*D(n(t*S))-a*S**3*(3*S*S-15*S+20))==0
def det(A):
 return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3]) for i in range(3))

J,W,Lv,Pv,AA,BB,R0,R1,Delta,E=setup(S)
PP=D.compose(t*X)*(-4*iv(3*a))
m0=iv(3)+(X-2)*(S+3)*iv(4)
assert m0+W(X,1)-W(X,0)==(X-2)*(X-S)
N,rem=divmod(PP-W(X,0),(X-2)*(X-S))
assert rem==0 and N.degree()==3 and N(1)==1
cc=N*N-N*R0; kk=N*R1-3*X*W(X,N)*iv(2)
cc,dc=divmod(cc,X-1); kk,dk=divmod(kk,X-1)
assert dc==dk==0
Pq=[]
for ai,bi in zip(AA,BB):
 v,r=divmod(ai+N*bi,J)
 assert r==0 and v.degree()<=3
 Pq.append(v)
mat=[[n(P[k])for k in range(4)]for P in (N,Pq[0],Pq[1])]
a0,a1,a2,a3=[n((-1)**i*det([r[:i]+r[i+1:]for r in mat]))for i in range(4)]
delta=n(a1*a1-a0*a2); assert delta!=0
s=n((a1*a2-a0*a3)*iv(delta)); pi=n((a2*a2-a1*a3)*iv(delta))
T=X*X-s*X+pi; c0=cc%T; c1=kk%T
dd=n(c0[0]*c1[1]-c0[1]*c1[0]); assert dd==1131
print('Paired affine, active origin: degree-20 field, distinct receiver square determinant 1131 modulo 1609.')
cut=(X-1)*(X-2)**2*(X-S)**2
eq=[]
for i in range(3):
 u=N*(X-2)*(X-S)*E(i,X,N,X)+AA[i]*Delta(X,N)
 q,r=divmod(u,cut); assert r==0 and q.degree()==5
 eq.append(q)
assert eq[0].gcd(eq[1]).gcd(eq[2]).degree()==0
print('Paired affine, active origin: same-clock exact degree-five constraints have constant gcd.')
