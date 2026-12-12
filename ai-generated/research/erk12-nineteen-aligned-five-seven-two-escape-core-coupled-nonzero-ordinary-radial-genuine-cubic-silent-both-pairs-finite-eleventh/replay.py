from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
import runpy
base=Path(__file__).resolve().parent.parent
p0=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-paired-same-ninth-exit'
assert sha256((p0/'SHA256SUMS').read_bytes()).hexdigest()=='30c71d61a2893b87d8a79da9265f94da51d36b5bf191d6e1ed9c90622a44fef3'
assert sha256((p0/'replay.py').read_bytes()).hexdigest()=='72344160207bd291c5f97231528dd157b90b5748fcd5634e193392e163a767e5'
with redirect_stdout(StringIO()):
 previous=runpy.run_path(str(p0/'replay.py'))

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
 return J,W,Lv,Pv,A,B,R0,R1,Delta,E,co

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

def inverse(A):
 n=len(A);M=[r[:]+[F(i==j)for j in range(n)]for i,r in enumerate(A)]
 for i in range(n):
  c=next((k for k in range(i,n) if M[k][i]!=0),None)
  if c is None:return None
  M[i],M[c]=M[c],M[i]
  u=M[i][i];M[i]=[j/u for j in M[i]]
  for c in range(n):
   if c!=i:
    u=M[c][i];M[c]=[p-u*q for p,q in zip(M[c],M[i])]
 return [q[n:]for q in M]
def solveMat(A,g):
 B=inverse(A)
 if B is None:return None
 return [sum((u*v for u,v in zip(r,g)),F(0))for r in B]

D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
def scout(p,tt,S0,y0,trial):
 global P,C,Z,X,zero,F
 P=p;C=fmpz_mod_poly_ctx(p);Z=C;X=C.gen();zero=C(0)
 Jg,Wg,Lg,PVg,AA0,BB0,R00,R10,Dg,Eg,co0=setup(S0)
 FF=fq_default_ctx(p,2,var='u');R=fq_default_poly_ctx(FF)
 Y=R.gen();nn=lambda P:R([FF(int(P[i]))for i in range(P.degree()+1)])
 W00=nn(Wg(X,0));Wv0=nn(Wg(X,1)-Wg(X,0))
 ellH=[nn(a)for a in Lg];AA=[nn(a)for a in AA0];BB=[nn(a)for a in BB0];R0,R1=nn(R00),nn(R10)
 W=lambda x,v:W00(x)+Wv0(x)*v
 j=nn(Jg)
 co=[[FF(a)for a in row]for row in co0]
 X=Y;Z=R;zero=R(0);F=FF
 t,S,y,xi=map(F,[tt,S0,y0,trial])
 A,B=D5(2*t),D5(t);rho=(16*B-5*A)/(3*A);kap=(S-rho)/(4*(S-1));sigma=1+kap
 PP=-4*D5(t*X)/(3*A)
 m=F(1)/3+(A+4*B)*(X-2)/(3*A)+kap*(X-1)*(X-2)
 K=(X-2)*(X-S)
 N,rm=divmod(PP-W00,K);assert rm==0 and m+Wv0==sigma*K
 vy=N(y)/sigma;wy=W(y,vy)
 ell=[(a(y)+b(y)*vy)/(vy*j(y))for a,b in zip(AA,BB)]
 Delta=lambda x:-5*x*j(x)
 def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v/5]
 def gam(x,v):return [(x*x-v)/2,(x**3-v)/3,(x**4+(x-2)*v)/4,(1-x)*v,(x**5+v*(x*x+x-3))/5]
 def E(i,x,v,w):
  T=(x**5,x*x*v,w)[i]
  return T-sum((a*b for a,b in zip(co[i],beta(x,v))),F(0))-ellH[i]*Delta(x)
 mk=lambda x,v:PP(x)-m(x)*v
 vv=[(y,v,mk(y,v))for v in (F(0),F(1))]
 def rows(vv,scale=False):
  L=[]
  for i in range(3):
   hc,ac=BB[i]-ell[i]*j,AA[i]
   if scale:
    hc,r0=divmod(hc,K);ac,r1=divmod(ac,K);assert r0==0 and r1==0
   L.append([hc,*[E(i,*a)for a in vv],ac])
  L.append([sigma*Z(1) if scale else sigma*K,*[Z(Delta(a[0]))for a in vv],-N if scale else -K*N])
  return L
 A10=rows(vv)
 B10,rm=divmod(det(A10),(X-1)*(X-2)**2*(X-S)**2*(X-y)**2)
 assert rm==0 and B10.degree()==2 and len(B10.roots())==2
 assert all(z.polynomial().degree()<=0 for z in B10.coeffs())
 assert all(x0.polynomial().degree()==1 and mul==1 for x0,mul in B10.roots())
 def rank_at(M0,x,n):
  for rows in combinations(M0,n):
   u=solveMat([[a(x)for a in rr[:n]]for rr in rows],[-rr[n](x)for rr in rows])
   if u is not None:
    assert all(sum((a(x)*c for a,c in zip(rr[:n],u)),rr[n](x))==0 for rr in M0)
    return u
  return None

 def gram(M0,u,k):
  A=[[a(u) for a in row[:k]]for row in M0];b=[-row[k](u)for row in M0]
  G=[[sum((a[i]*a[j]for a in A),F(0))for j in range(k)]for i in range(k)]
  c=[sum((r[i]*z for r,z in zip(A,b)),F(0))for i in range(k)]
  return solveMat(G,c)
 assert gram(A10,F(1),3)==rank_at(A10,F(1),3) and gram(A10,F(1),3) is not None
 Ru=-(S-2)*whv(S)/f0(S)*X*(X-1)*(X-2)/(S*(S-1)*(S-2))
 def eq(x,v,w):
  return [v*R1(x)-3*x*w/2,v*Ru(x)+(x-2)*w,v*j(x)]
 def rhs(x,v,w):return v*v-v*R0(x)
 records=[]
 for xx,mul in B10.roots():
  M0=gram(A10,xx,3);assert M0 is not None and M0==rank_at(A10,xx,3)
  v10,b0,b1=M0;w10=mk(xx,v10)
  assert w10==W(xx,v10)+(b0+b1)*Delta(y)
  if xi in (F(1),F(2),S,y,xx):return 'old xi'
  ww=[*vv,(xx,v10,w10)]
  A11=rows(ww,True)
  den0=det([row[:-1]for row in A11]);num0=det([[-row[-1],*row[1:-1]]for row in A11])
  dd,r0=divmod(den0,X-y);no,r1=divmod(num0,X-y)
  assert r0==r1==0 and dd.degree()==0 and no.degree()<=3
  assert no(1)==dd(1) and no(xx)==v10*dd(xx)
  for ai in range(1,4):
   aq,ae=divmod(det([[(-row[-1] if k==ai else row[k])for k in range(4)]for row in A11]),X-y)
   assert ae==0 and aq.degree()<=4
  if any(dd(a)==0 for a in (F(1),xx,xi)):return 'eleventh repivot'
  M1=rank_at(A11,xi,4)
  if M1 is None:return 'eleventh rank'
  v11=M1[0];c0,c1,ct=[K(xi)*u for u in M1[1:]];w11=mk(xi,v11)
  assert v11==no(xi)/dd(xi)
  assert w11==W(xi,v11)+(c0+c1)*Delta(y)+ct*Delta(xx)
  sqs=[(y,vy,wy),(xx,v10,w10),(xi,v11,w11)]
  pars=solveMat([eq(*rr)for rr in sqs],[rhs(*rr)for rr in sqs])
  if pars is None:return 'free square pivot'
  Vp=no/dd[0];Wp=PP-m*Vp
  sqA=[[Z(a)for a in eq(*rr)]for rr in sqs[:2]]+[eq(X,Vp,Wp)]
  sqB=[Z(rhs(*rr))for rr in sqs[:2]]+[rhs(X,Vp,Wp)]
  den0,rest=divmod(det(sqA),(X-1)*(X-xx));assert rest==0 and den0.degree()<=4 and den0(xi)!=0
  for ai in range(3):
   aq,ae=divmod(det([[sqB[j] if k==ai else row[k]for k in range(3)]for j,row in enumerate(sqA)]),(X-1)*(X-xx))
   assert ae==0 and aq.degree()<=4 and aq(xi)==pars[ai]*den0(xi)
  k,u,l=pars
  R3=R0+k*R1+u*Ru+l*j;q=-3*k*X/2+u*(X-2)
  vz=R3(y)-q(y)*m(y)-vy;wz=mk(y,vz)
  v7=R3(S)-q(S)*m(S)-f0(S);w7=mk(S,v7)
  if vz==vy or v7==f0(S) or k==-4:return 'true old head difference'
  tau98=(wz-W(y,vz))/Delta(y)
  tau109=(b1-vy*(b0+b1))/(vz-vy);tau108=b0+b1-tau109
  tau119=(c1-vy*(c0+c1))/(vz-vy);tau118=c0+c1-tau119
  for i,r0 in enumerate(ell):
   assert (AA[i](y)+vz*(BB[i](y)-r0*j(y))+tau98*E(i,y,vy,wy)(y))==0
  base=[(F(1),F(1),F(0)),(F(2),F(-4),F(0)),(F(2),k,-(k+4)/3),(S,f0(S),whv(S)),(S,v7,w7)]
  M=[[v[i]for v in [beta(x,h)for x,h,w in base]]for i in range(5)]
  MI=inverse(M)
  if MI is None:return 'old fit rank'
  def fit(fun):
   vals=[fun(x,v,w)for x,v,w in base]
   return [sum((vals[i]*MI[i][j]for i in range(5)),F(0))for j in range(5)]
  don=[(y,vy,wy),(y,vz,wz),(xx,v10,w10),(xi,v11,w11)]
  nds=base+don;nt=[[],[],[],[],[],[],[tau98],[tau108,tau109],[tau118,tau119,ct]]
  def phi(x):
   z=t*x
   return 132*z**7/7-330*z**6/6+300*z**5/5-120*z**4/4+20*z**3/3-z*z/2
  M7=[[v*x**j for j in range(5)]+[w*x**j for j in range(3)]+[phi(x)]for x,v,w in nds]
  if inverse(M7) is None:return 'grade seven rank'
  A12=rows(don)
  for idx,fn in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
   ft=fit(fn);sg=lambda x:x**7/7 if idx==0 else 0*x
   I=dot(ft,gam(X,F(0)));IV=dot(ft,gam(X,F(1)))-I
   old=[fn(x,v,w)-dot(ft,beta(x,v)) for x,v,w in don]
   vals=[I(x)+IV(x)*v+sum((a*b for a,b in zip(old,taps)),F(0))-sg(x)for (x,v,w),taps in zip(nds,nt)]
   cf=solveMat(M7,vals);assert cf is not None
   PQ,QQ,t1=Z(cf[:5]),Z(cf[5:8]),cf[8]
   A12.append([IV-PQ-Wv0*QQ,*[d-Delta(x)*QQ for d,(x,v,w) in zip(old,don)],I-sg(X)-W00*QQ-t1*phi(X)])
  BB12=det([z for i,z in enumerate(A12)if i!=4])
  cut=(X-1)*(X-2)**2*(X-S)**2*(X-y)**2*(X-xx)*(X-xi)
  rr,rm=divmod(BB12,cut);assert rm==0
  if rr.degree()!=2:return 'degree 12'
  for a in (F(1),xx,xi):
   gx=gram(A12,a,5)
   assert gx is not None and gx==rank_at(A12,a,5)
  g=rr
  for ii in ([0,1,2,3,4],[0,1,2,3,5],[0,1,2,3,6]):
   M1=[A12[i]for i in ii]
   DD=det([rr[:-1]for rr in M1]);NN=det([[-rr[-1],*rr[1:-1]]for rr in M1])
   sq=NN*NN-NN*DD*R3-q*DD*(PP*DD-m*NN)
   su,rem=divmod(sq,(X-1)*(X-xx)*(X-xi));assert rem==0
   g=g.gcd(su)
  if g.degree()!=0:return 'twelve gcd remains'
  records.append((str(xx),str(rr.monic())))
 assert len(records)==2
 return records
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
f0=lambda x:x*x*(2-x)
whv=lambda x:x*x*(x-1)*(3*x-7)/3

C0=fmpz_mod_poly_ctx(29)
Fx=C0(previous['F138'].coeffs())
assert Fx.degree()==138 and Fx(2)==0 and Fx.derivative()(2)!=0
print('degree 138: unique original S and x residues 7 and 17, and irreducible virtual tenth quadratic at (29,2)')
res=scout(29,2,7,17,3)
assert len(res)==2
print('eleventh virtual head denominator constant and numerator degree at most three; scaled tap degree at most four')
print('silent square Cramer degrees at most four after exact earlier-root divisions')
print('both tenth embeddings: original twelfth residual and three divided squares have constant common gcd at trial eleventh X=3')
print('finite candidate eleventh clocks over each genuine F138/tenth field; no exclusion yet')
