#!/usr/bin/env python3
# Exact paired-frame original row reduction, scale projection, and physical tenth.

import sympy as s
from sympy import Rational as R
from itertools import permutations
x,v,S,z=s.symbols('x v S z')
f=lambda q:q*q*(2-q)
w=lambda q:q*q*(q-1)*(3*q-7)/3
bb=lambda q,u:[q,q*q,q**3,u,q**4+(q-1)*u/5]
gg=lambda q,u:[(q*q-u)/2,(q**3-u)/3,(q**4+(q-2)*u)/4,(1-q)*u,(q**5+u*(q*q+q-3))/5]
pts=[(1,1),(2,-4),(2,0),(S,f(S)),(S,0)]
W0=s.cancel(5*(gg(x,v)[-1]-((S+3)*gg(x,v)[2]-(2+3*S)*gg(x,v)[1]+2*S*gg(x,v)[0])))

H=[0,0,-R(4,3),w(S),-S**3*(3*S*S-15*S+20)/12]
for (xi,vi),hi in zip(pts,H):assert s.cancel(W0.subs({x:xi,v:vi})-hi)==0
cs=[]
for slope2,slopeD,payD,p2,pS in [(0,0,1,32,S**5),(4,S+2,1,0,0),(-R(1,3),-(S+3)/4,0,-R(4,3),H[-1])]:
 zer=slope2-slopeD
 pf=s.Poly(s.cancel(s.interpolate([(0,0),(1,payD-zer-5*slopeD),(2,p2-80*slopeD),(S,pS-5*slopeD*S**4)],x)),x)
 cs.append([pf.nth(1),pf.nth(2),pf.nth(3),zer,5*slopeD])
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
I=[s.cancel(dot(row,gg(x,v)))for row in cs]
sf=[x**6/6,0,0]
Lv=[];Pv=[];AA=[];BB=[]
for i in range(3):
 l0=[-1,3,0][i]
 ls=s.cancel((I[i].subs({x:S,v:0})-s.sympify(sf[i]).subs(x,S))/H[-1])
 L=s.cancel(l0+(ls-l0)*(x-2)/(S-2));Lv.append(L)
 vals=[s.cancel((I[i].subs({x:a,v:b})-s.sympify(sf[i]).subs(x,a)-w0*L.subs(x,a))/b)
       for a,b,w0 in ((s.Integer(1),1,0),(s.Integer(2),-4,0),(S,f(S),w(S)))]
 Pd=s.cancel(s.interpolate(list(zip([1,2,S],vals)),x));Pv.append(Pd)
 C=s.cancel(I[i]-sf[i]-W0*L-v*Pd)
 AA.append(s.cancel(C.subs(v,0)));BB.append(s.cancel(C.diff(v)))

from sympy import factor,cancel,Poly,resultant
T2=3*S*S-15*S+20
drv=[-10*S,5*(2+3*S),-5*(S+3),0,5]
DD=cancel((x-1)*v-dot(drv,bb(x,v)))
J=(x-1)*(x-2)*(x-S)
assert cancel(DD+5*x*J)==0
TS=[x**5,x*x*v,W0]
E=[];sf0=[]
for i in range(3):
 r=cancel(TS[i]-dot(cs[i],bb(x,v))-Lv[i]*DD)
 E.append(r)
aa=[cancel(a/(x*x*(x-2)*(x-S)))for a in AA[:2]]
bb1=[cancel(b/((x-2)*(x-S)))for b in BB[:2]]

assert cancel(DD+5*x*J)==0
assert cancel(s.resultant(aa[0],aa[1],x)+S*(S-2)**2/(144*T2))==0
from sympy import factor,cancel,Poly,resultant,QQ,div
from flint import fmpz_mpoly_ctx, fmpz_poly
t=s.symbols('t')
d5=lambda q:132*q**5-330*q**4+300*q**3-120*q*q+20*q-1
A=d5(2*t); B=d5(t); T2=3*S*S-15*S+20
F=16*d5(t*S)-A*S**3*T2
L=Poly(F,S,t,domain=QQ).exquo(Poly(S-2,S,t,domain=QQ)).as_expr()
assert Poly(L,S,t).degree_list()==(4,5)
P0,rem=div(-16*d5(t*x)-12*A*W0.subs(v,0),(x-2)*(x-S),x)
assert cancel(rem+(x-2)*L)==0

sigmaN=(15*S-7)*A-16*B
T=(x-2)*(x-S)
ra0=cancel(12*T2*AA[0]/(x*x*T))
ra1=cancel(4*T2*AA[1]/(x*x*T))
drv=[-10*S,5*(2+3*S),-5*(S+3),0,5]
Delta=cancel((x-1)*v-dot(drv,bb(x,v)))
E1=cancel((x*x*v-dot(cs[1],bb(x,v))-Lv[1]*Delta)/T)
re1=cancel(T2*E1.subs(v,0)/x)
Rd=-3*S*S+2*S*x+11*S-5*x-10
assert cancel(E[0]+S*x*(x-1)*T*Rd/T2)==0
assert cancel(E1.diff(v)-1)==0
F0=-(S*Rd*P0+5*A*x*x*ra0)
F1=P0*sigmaN*x*re1+(S-1)*T2*P0**2-15*A*x**3*(x-1)*sigmaN*ra1
F1b,re=div(F1,x-1,x)
assert Poly(re,S,t,domain=QQ).rem(Poly(L,S,t,domain=QQ)).is_zero
ctx=fmpz_mpoly_ctx.get(('S','t','x'),'lex')
def lp(p): return ctx.from_dict({m:int(c)for m,c in Poly(p,S,t,x,domain=QQ).clear_denoms(convert=True)[1].primitive()[1].terms()})
p0,p1,pl=map(lp,(F0,F1b,L))
assert tuple(p0.degrees())==(6,5,4) and tuple(p1.degrees())==(8,10,5) and tuple(pl.degrees())==(4,5,0)
res=p0.resultant(p1,'x')
assert tuple(res.degrees())==(42,65,0)
tt=lp(T2)
count=0
while True:
 qq,rr=divmod(res,tt)
 if not rr.is_zero():break
 res=qq;count+=1
assert count==4 and tuple(res.degrees())==(34,65,0)
out=res.resultant(pl,'S').to_dict()
assert all(i==k==0 for i,j,k in out)
deg=max(j for i,j,k in out)
rt=fmpz_poly([out.get((0,j,0),0)for j in range(deg+1)])



from flint import fmpz_mod_poly_ctx
from hashlib import sha256
def ev(p,tt,row,S0=None):
 C=fmpz_mod_poly_ctx(p)
 ix=0 if S0 is None else 2
 cs=[0]*(row.degrees()[ix]+1)
 for m,c in row.to_dict().items():
  if S0 is None:assert m[2]==0
  cs[m[ix]]+=int(c)*pow(tt,m[1],p)*(1 if S0 is None else pow(S0,m[0],p))
 return C(cs)
ft=lambda p:fmpz_poly([int(p.nth(j))for j in range(p.degree()+1)])
G1=Poly(A-2*B,t);G2=Poly(A-704*t**5,t)
assert deg==342
qR,qr=divmod(rt,ft(Poly(t,t))**4*ft(Poly(A,t))**12*ft(G1)**4*ft(G2)**24)
assert qr==0 and qR.degree()==138
F138=[g for g,m in rt.factor()[1] if g.degree()==138][0]
assert qR/qR.content() in (F138,-F138)
assert G1.is_irreducible and G2.is_irreducible
print('paired cubic radial projection: degree 342, only two quintics and irreducible degree 138 after physical t,A guards')
print('degree-138 primitive numerator hash:',sha256(','.join(str(c)for c in F138.coeffs()).encode()).hexdigest())
def good(p,tt,F):
 C=fmpz_mod_poly_ctx(p);Z=C(F.coeffs())
 assert Z.degree()==F.degree() and Z(tt)==0 and Z.derivative()(tt)!=0
 assert tt!=0 and int(A.subs(t,tt))%p!=0
good(23,3,ft(G1))
K=fmpz_mod_poly_ctx(23)
L0,rem=divmod(ev(23,3,pl),K.gen()-1)
assert rem==0 and L0.degree()==3 and L0.gcd(ev(23,3,res)).degree()==0
assert Poly(L.subs(S,1),t,domain=QQ).rem(G1).is_zero
good(23,5,ft(G2))
L0=ev(23,5,pl)
assert L0.degree()==3 and L0.gcd(ev(23,5,res)).degree()==0
lp4=Poly(Poly(L,S).nth(4),t,domain=QQ)
assert lp4.rem(G2).is_zero
print('both quintic fields excluded by exact S-1 deflation or exact leading drop at the indicated simple places')
good(29,2,F138);R=fmpz_mod_poly_ctx(29)
ll,qq=ev(29,2,pl),ev(29,2,res)
assert ll.degree()==4 and ll.gcd(qq)==R.gen()-7
fa,fb=ev(29,2,p0,7),ev(29,2,p1,7)
assert fa.degree()==4 and fb.degree()==5 and fa.gcd(fb)==R.gen()-17
print('degree 138: good place (29,2), true S residue 7 and common late clock residue 17')

from flint import fmpz_mod_poly_ctx
from itertools import permutations,combinations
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

from flint import fq_default_ctx, fq_default_poly_ctx
from functools import reduce
from math import lcm
def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)

def reduce_rows(rows):
 n=0
 for i in range(3):
  indices=[l for l in range(n,4) if rows[l][i]!=0]
  if not indices:continue
  l=indices[0];rows[l],rows[n]=rows[n],rows[l]
  u=rows[n][i];rows[n]=[q/u for q in rows[n]]
  for h in range(4):
   if h!=n:
    q=rows[h][i];rows[h]=[a-q*b for a,b in zip(rows[h],rows[n])]
  n+=1
 return n,rows

def go(p,tt,S,y):
 global P,C,Z,X,zero
 P=p;C=fmpz_mod_poly_ctx(p);Z=C;X=C.gen();zero=C(0)
 D5=C([-1,20,-120,300,-330,132]);aa=n(D5(2*tt));bb=n(D5(tt))
 rho=n((16*bb-5*aa)*iv(3*aa))
 kap=n((S-rho)*iv(4*(S-1)))
 m=iv(3)+(X-2)*(aa+4*bb)*iv(3*aa)+kap*(X-1)*(X-2)
 PP=-4*D5.compose(tt*X)*iv(3*aa)
 J,W,L,Pv,A,B,R0,R1,Delta,E=setup(S)
 DD=n(1+kap)
 assert DD!=0 and m+(W(X,1)-W(X,0))==(X-2)*(X-S)*DD
 NN,rem=divmod(PP-W(X,0),(X-2)*(X-S));assert rem==0
 vy=n(NN(y)*iv(DD));wy=n(W(y,vy))
 kv=n(vy*R1(y)-3*y*wy*iv(2))
 assert kv!=0
 k=n((vy*vy-vy*R0(y))*iv(kv))
 RR=R0+k*R1;q=-3*k*X*iv(2)
 vz=n(RR(y)-q(y)*m(y)-vy)
 wz=n(PP(y)-m(y)*vz); inc=n(wz-W(y,vz))
 dy=n(Delta(y,vy));dz=n(Delta(y,vz));assert dy==dz and dy!=0
 tau=n(inc*iv(dy))
 assert vy!=vz and tau!=0 and k!=0
 assert vy!=0 and vz!=0
 assert n(vy*vy-vy*RR(y)-q(y)*wy)==0 and n(vz*vz-vz*RR(y)-q(y)*wz)==0
 li=[n((a(y)+vy*b(y))*iv(vy*J(y)))for a,b in zip(A,B)]
 mat=[]
 for i,l in enumerate(li):
  ey=E(i,y,vy,X);ez=E(i,y,vz,X)+int(i==2)*inc
  assert n((A[i]+vz*(B[i]-l*J))(y)+tau*ey(y))==0
  mat.append([B[i]-l*J,ey,ez,A[i]])
 mark=(X-2)*(X-S)
 mat.append([mark*DD,C(dy),C(dz),-mark*NN])
 e0=[(r[1](0),r[2](0))for r in mat[:3]]
 assert all(a(0)==0 for a in A)
 assert any(n(a*d-b*c)!=0 for (a,b),(c,d) in combinations(e0,2))
 D10=det(mat)
 cut=(X-1)*(X-2)**2*(X-S)**2*(X-y)**2
 R,rem=divmod(D10,cut)
 assert rem==0 and D10.degree()==9 and R.degree()==2 and R.gcd(R.derivative()).degree()==0
 dq=lcm(*(a.degree()for a,m in R.factor()[1])); Fq=fq_default_ctx(p,dq,var='u'); Zq=fq_default_poly_ctx(Fq)
 lf=lambda P: Zq([Fq(int(P[i]))for i in range(P.degree()+1)])
 for x,v0 in [(1,1)]:
  rank,rx=reduce_rows([[Fq(int(a(x)))for a in row]for row in mat])
  assert rank==3 and [-rx[i][3]for i in range(3)]==[Fq(v0),Fq(0),Fq(0)]
 roots=lf(R).roots()
 assert len(roots)==2 and all(mu==1 for x,mu in roots)
 errors=[]
 for x,mu in roots:
  rank,rx=reduce_rows([[lf(a)(x)for a in row]for row in mat])
  assert rank==3 and rx[3][3]==0
  v,TY,TZ=[-rx[i][3]for i in range(3)]
  WW=lf(W(X,0))(x)+lf(W(X,1)-W(X,0))(x)*v+TY*Fq(dy)+TZ*Fq(dz)
  errors.append(v*v-v*lf(RR)(x)-lf(q)(x)*WW)
 assert k==6 and (vy,vz)==(8,10)
 assert len(errors)==2 and all(err!=0 for err in errors)
 print('active origin: k5=6, V8=8, V9=10; both exact tenth residues violate the true square; numerical origin excluded by original rank')


go(29,2,7,17)
