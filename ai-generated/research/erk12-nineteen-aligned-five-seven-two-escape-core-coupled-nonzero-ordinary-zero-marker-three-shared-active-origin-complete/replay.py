#!/usr/bin/env python3
# The README proves characteristic-zero applicability; all checks below are exact.
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from collections import Counter
p=1697; C=fmpz_mod_poly_ctx(p); X0=C.gen(); D5=C([-1,20,-120,300,-330,132])
fixed=sorted(int(x)for x,m in D5.roots()); assert fixed==[216,337,849,1361,1482]
F=fq_default_ctx(p,2,var='u'); Z=fq_default_poly_ctx(F); X=Z.gen(); zero=Z(0)
lift=lambda pol:Z([F(int(c)) for c in pol.coeffs()])
def f(X):return X*X*(2-X)
def W(X,V):return (-X**3*(3*X*X-15*X+20)+(14-3*X*X-3*X)*V)/12
def comp(U,A,B):return sum((U[i]*B**i*A**(U.degree()-i) for i in range(U.degree()+1)),zero)
bad=[]; out=Counter()
for a,b in permutations(fixed,2):
 t=pow(2,-1,p)*a%p; BB=F(b)/F(t)
 N0=(D5//((X0-a)*(X0-b))).compose(t*X0);assert N0(1)!=0
 N=lift(N0)/F(int(N0(1))); HH,rem=divmod(N-f(X),X-1);assert rem==0
 if HH.degree()!=2 or HH.gcd(HH.derivative()).degree()!=0:
  bad.append(('harm degree',a,b,str(HH)));continue
 roots=[v for v,m in HH.roots()];assert len(roots)==2 and all(x not in (0,1,2,BB) for x in roots) and BB not in (0,1,2)
 for S,L in permutations(roots+[BB],2):
  e=S+L;j=S*L;U=7*e-3*j-16; q2=4-2*e+j
  if U==0 or q2==0 or j==0:bad.append(('U',a,b,str(S),str(L)));continue
  R=f(X)+2*X*(X-1)*(X-2-U)/U;q=6*q2*X/U
  E=N*N-N*R-q*W(X,N)
  cut=X-1
  for r in (S,L):
   if r!=BB:cut*=X-r
  H,rem=divmod(E,cut)
  if rem!=0 or H.degree()!=6-cut.degree():
   bad.append(('E',a,b,str(S),str(L),H.degree(),str(H)));continue
  A=(3*e-6)*X-3*j; B=3*j*(X-2)
  M=comp(H,A,B)
  g2=H.gcd(M)
  if g2.degree()>0:
   Gs=-(X-1)*(3*X-7)/3-(X-1)*(X*X-e*X+j)/(3*q2)
   K=(X-2)*W(X,N)-N*Gs
   Dp=-X*(X-2)**2*(N-f(X))/6
   md=max(K.degree(),Dp.degree())
   R2=sum(((K*Dp[jd]-Dp*K[jd])*X**(jd-1-i)*B**i*A**(md-1-i)
          for jd in range(1,md+1) for i in range(jd)),zero)
   g2=g2.gcd(R2)
   if g2.degree()>0:bad.append(('reg reg',a,b,str(S),str(L),str(g2)))
  if M(BB)==0:bad.append(('mix',a,b,str(S),str(L)))
  if BB not in (S,L):
   dv=(5*e*BB**2-4*e*BB-6*j*BB+6*j-4*BB**3+2*BB**2)/(4*BB)
   line=BB*(BB-2)*(BB-1)*(BB*BB-e*BB+j)+dv*(X-f(BB))
   sq=X*X-X*R(BB)-q(BB)*W(BB,X)
   if sq.gcd(line).degree()!=0:bad.append(('same host',a,b,str(S),str(L),str(sq.gcd(line))))
  out['distinct']+=1
assert not bad,bad
assert out=={'distinct':120}
print('Three shared roots, active literal origin: all 120 distinct sixth/seventh frames excluded by real eighth/ninth constraints.')

from flint import fmpz_mod_poly_ctx
from itertools import permutations
from collections import Counter
P=1697; C=fmpz_mod_poly_ctx(P); X=C.gen(); zero=C(0); D=C([-1,20,-120,300,-330,132]); rr=sorted(int(r) for r,m in D.roots())
assert rr==[216,337,849,1361,1482]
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

out=Counter();failed=[]
def det(A):
 return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3]) for i in range(3))
for a,b in permutations(rr,2):
 t=n(a*iv(2)); S=n(b*iv(t)); assert len({0,1,2,S})==4 and wh(S)!=0
 G0=(D//((X-a)*(X-b))).compose(t*X); assert G0(1)!=0
 G=G0*iv(G0(1)); assert G.degree()==3
 J,W,Lv,Pv,A,B,R0,R1,Delta,E=setup(S)
 C0=(G*G-G*R0);K0=G*R1-3*X*W(X,G)*iv(2)
 C0,dc=divmod(C0,X-1);K0,dk=divmod(K0,X-1);assert dc==dk==0
 Pq=[]
 for ai,bi in zip(A,B):
  v,r=divmod(ai+G*bi,J);assert r==0;assert v.degree()<=3;Pq.append(v)
 mat=[[n(P[k])for k in range(4)]for P in (G,Pq[0],Pq[1])]
 a0,a1,a2,a3=[n((-1)**i*det([r[:i]+r[i+1:]for r in mat]))for i in range(4)]
 delta=n(a1*a1-a0*a2)
 if delta==0:failed.append(('cofactor',a,b,(a0,a1,a2,a3)));continue
 s=n((a1*a2-a0*a3)*iv(delta));pi=n((a2*a2-a1*a3)*iv(delta))
 T=X*X-s*X+pi; a0=C0%T;a1=K0%T
 dd=n(a0[0]*a1[1]-a0[1]*a1[0])
 if dd==0:failed.append(('both square',a,b,s,pi,str(a0),str(a1)))
 out['paired']+=1
assert not failed,failed
assert out=={'paired':20}
print('Three shared roots, active literal origin: all 20 paired sixth/seventh frames excluded by the two original squares.')
