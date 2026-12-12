
# Real origin8/right-coincident raw9-clean10: actual paid frame and marker.
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from math import isqrt
pre=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
 _base=run_path(str(next(pre.glob('*shared-marker-clean-seven-nonzero-raw-nine-conic-zero-tap/replay.py'))))
globals().update({n:v for n,v in _base.items()if not n.startswith('__')})

# x denotes physical9=10; r0 not used by the two-input marker.
x=z
Xi0=9*S0**3-39*S0*S0+50*S0-12
Ga=(-9*S0**3+21*S0*S0+8*S0-20)*z0+(6*S0*S0-18*S0+8)*z0*z0+18*S0**3-66*S0*S0+60*S0
vx=Rat(z0*Ga,Xi0); wx=Wa(x,vx)
bb=-3*S0*S0+2*S0*z0+11*S0-5*z0-10
rsub=(5*(S-2)**2*x-S*(S-2)*(3*S-5))/T
assert (rsub-x-Rat(S0*bb,T0)).n==0
bG=Ga.resultant(bb,'z')
f2=9*S0*S0-46*S0+60
pbg=Rat(bG,(S0-3)*(S0-2)*(3*S0-5)*f2)
assert pbg.n.degrees()==pbg.d.degrees()==(0,0,0,0) and pbg.n!=0
for Sval,xval in ((3,4),(fmpq(5,3),0)):
 assert bb.compose(z0,r0,C.constant(Sval),u0).gcd(z0-xval)==z0-xval
ifx=Xi0.compose(z0,r0,C.constant(3),u0);assert ifx==30
assert 46**2-4*9*60<0
G0=Wa(s0,s1)
Xb=[s0,s1,s2,S]
fs=[prod((x-b)/(a-b)for a0,b in enumerate(Xb)if a0!=i)for i,a in enumerate(Xb)]
cas=(S**3*T/8+fmpq(3,2)*W[3])/V[3]
ca=fmpq(3,2)*x*wx-vx*(-fs[2]+S*cas*fs[3])
cb=-fmpq(3,2)*wx-vx*(-fmpq(3,2)*G0*fs[0]+fs[2]/2-cas*fs[3])
cc=-vx*fs[1];cd=x
gs=[ca,cb,cc,cd]
Ld=C.constant(1)
for a in gs:Ld=(Ld//Ld.gcd(a.d))*a.d
gs=[a.n*(Ld//a.d)for a in gs]
gc=gs[0]
for v in gs[1:]:gc=gc.gcd(v)
for a,b in ((Ld,(S0-1)*Xi0),(gc,z0)):
 a=Rat(a,b)
 assert a.n.degrees()==a.d.degrees()==(0,0,0,0) and a.n!=0

gs=[dv//gc for dv in gs]

uu=Rat(u0,rho=False)
Ff=fit([u**5 for u in X])
Dr=lambda a,v:dp(Ff,g(a,v))-a**6/6
l2=Dr(s2,s0)/W[2];lS=Dr(S,s0)/W[4]
ell=lambda a:((S-a)*l2+(a-2)*lS)/(S-2)
Db=lambda a,v:Dr(a,v)-ell(a)*Wa(a,v)
orig0=Db(s0,uu)/uu
assert (orig0-Db(s0,s1)).n==0
rv=[s1,Rat(-4),V[3],s1];rx=[s1,s2,S,s0]
lr=[prod((z-b)/(a-b)for j,b in enumerate(rx)if j!=i)for i,a in enumerate(rx)]
f03=Db(z,uu)-uu*dp(lr,[Db(x,v)/v for x,v in zip(rx,rv)])
ex=f03/Rat(Xi0*u0-z0*Ga)
assert (ex+Rat(z0*(z0-2)*(z0-S0),12*T0)).n==0
B0=lambda x,v:[x,x*x,x**3,v,x**4+fmpq(1,5)*(x-1)*v]
U0=lambda a,v:(a-1)*v-dp(UU,B0(a,v))
uu0=U0(z,uu)
assert (uu0+5*z*(z-1)*(z-2)*(z-S)).n==0 and U0(s0,uu).n==0
ex0=z**5-dp(Ff,B0(z,uu))-ell(z)*uu0
assert (ex0+Rat(S0*z0*(z0-1)*(z0-2)*(z0-S0)*bb,T0)).n==0
assert (dp(Ff,B0(s0,uu))).n==0
D00=Db(z,s0)
assert (D00-Rat(z0*z0*(z0-2)*(z0-S0)*Ga,12*T0)).n==0
tau=-D00/ex0
assert (tau-Rat(z0*Ga,12*S0*(z0-1)*bb)).n==0
Zr=z0*(z0-2)*(2*z0-5)-S0*(3*z0*z0-15*z0+20)
assert (Wa(z,s0)+tau*uu0-Rat(-z0**3*T0*Zr,12*S0*bb)).n==0
assert (Wa(s0,uu)-uu*Wa(s0,s1)).n==0
print('origin8 coincident9/10: actual raw grade and paired clean driver identities',flush=True)

def quartic_projection(C2,D,E):
 from flint import fmpz,fmpz_poly,fmpq_poly
 from math import lcm,gcd
 def qadd(a,b):return tuple(x+y for x,y in zip(a,b))
 def qsub(a,b):return tuple(x-y for x,y in zip(a,b))
 def qscale(c,a):return tuple(c*x for x in a)
 def qmul(a,b):
  def m(e,f):
   a,b=e;c,d=f
   ac=a*c;bd=b*d
   return ac-179685*bd,(a+b)*(c+d)-ac+989*bd
  e=(a[0],a[2]);f=(a[1],a[3]);g=(b[0],b[2]);h=(b[1],b[3])
  a,b=m(e,g);c,d=m(f,h);i,j=m(qadd(e,f),qadd(g,h))
  return (a-179685*d,i-a-c,b+c+990*d,j-b-d)
 def qm(*args):
  x=args[0]
  for a in args[1:]:x=qmul(x,a)
  return x
 def qdeg(a):return max(x.degree() for x in a)
 def qtr(a,n):return tuple(type(p)(p.coeffs()[:n])for p in a)
 def qrv(a,n):return tuple(type(p)([p[n-i]for i in range(n+1)])for p in a)
 def powQ(a,n):
  T=type(a[0]);b=tuple(T([int(i==0)])for i in range(4))
  while n:
   if n&1:b=qm(a,b)
   n//=2
   if n:a=qm(a,a)
  return b
 def frac(a):return tuple(fmpq_poly(p.coeffs())for p in a)
 def dq(k,v):
  n=qdeg(k);m=qdeg(v);assert n>=m
  k,v=frac(k),frac(v)
  rk,rv=qrv(k,n),qrv(v,m)
  ep=fmpq_poly([179685,0,-990,0,1])
  lead=fmpq_poly([a[0]for a in rv]);g,u,_=lead.xgcd(ep);assert g.degree()==0
  h=(u/g[0])%ep
  ini=tuple(fmpq_poly([h[i]])for i in range(4))
  two=tuple(fmpq_poly([2*int(i==0)])for i in range(4))
  nn=1;size=n-m+1
  while nn<size:
   nn=min(nn*2,size)
   ini=qtr(qm(ini,qsub(two,qtr(qm(qtr(rv,nn),ini),nn))),nn)
  q=qrv(qtr(qm(qtr(rk,size),ini),size),n-m)
  assert qm(q,v)==k
  return q

 def coeffy(P):
  cs=[ [ {} for i in range(4) ]for _ in range(P.degrees()[2]+1)]
  cd=lcm(*(int(c.denominator)for c in P.to_dict().values()))
  for (a,t,y,s),c in P.to_dict().items():
   assert t==0
   cs[y][a][s]=int(cd*c)
  return [tuple(fmpz_poly([v.get(i,0)for i in range(max(v,default=-1)+1)])for v in row)for row in cs]

 A=coeffy(D);B=coeffy(E)
 def primitive(v):
  h=gcd(*(int(p.content())for a in v for p in a))
  assert h!=0
  return [tuple(p//h for p in a)for a in v]
 A,B=primitive(A),primitive(B)
 n=12
 m=len(B)-1
 assert len(A)==n+1 and m<=n
 B.extend([tuple(fmpz_poly()for k in range(4))]*(n-m))
 degree_cap=n*(D.degrees()[3]+E.degrees()[3])
 assert degree_cap<=672
 Q0=tuple(fmpz_poly()for k in range(4))
 H=[[Q0 for k in range(n)]for j in range(n)]
 for i in range(1,n+1):
  for j in range(i):
   d=qsub(qm(A[i],B[j]),qm(A[j],B[i]))
   for k in range(i-j):
    I,J=i-1-k,j+k;H[I][J]=qadd(H[I][J],d)
 assert all(H[i][j]==H[j][i]for i in range(n)for j in range(n))
 assert all(qdeg(a)<=D.degrees()[3]+E.degrees()[3]for row in H for a in row)
 eq=fmpq_poly([179685,0,-990,0,1])
 q0=tuple(fmpz(0)for i in range(4));q1=(fmpz(1),*q0[1:])
 def inv(a):
  b=fmpq_poly(list(a));g,u,_=b.xgcd(eq);assert g.degree()==0 and g[0]!=0
  v=(u/g[0])%eq
  dd=lcm(*(int(v[j].denominator)for j in range(4)))
  return tuple(fmpz(int(v[j]*dd))for j in range(4)),dd
 def determinant_at(q):
  h=[[tuple(a(q)for a in p)for p in row]for row in H]
  d=q1;sg=1;sym=True
  for k in range(n-1):
   j=next((j for j in range(k,n)if h[j][k]!=q0),None)
   if j is None:return q0
   if j!=k:
    sym=False;h[k],h[j]=h[j],h[k];sg=-sg
   u,den=inv(d)
   d=h[k][k]
   for i in range(k+1,n):
    for j in range(i if sym else k+1,n):
     x=qsub(qm(d,h[i][j]),qm(h[i][k],h[k][j]))
     x=qm(x,u)
     assert all(c%den==0 for c in x)
     h[i][j]=tuple(c//den for c in x)
     if sym:h[j][i]=h[i][j]
   for i in range(k+1,n):h[i][k]=q0
  return qscale(sg,h[-1][-1])
 def Vpol(x):
  return tuple(fmpz(a)for a in x)
 values=[]
 for j in range(degree_cap+1):
  values.append(determinant_at(j))
  if j%168==0:print('exact quartic scale evaluations',j,flush=True)
 P=tuple(fmpz_poly()for i in range(4));basis=fmpz_poly([1]);fac=fmpz(1)
 for k in range(degree_cap+1):
  v=values[0]
  assert all(a%fac==0 for a in v)
  P=qadd(P,tuple((a//fac)*basis for a in v))
  fac*=k+1;basis*=fmpz_poly([-k,1])
  values=[qsub(b,a)for a,b in zip(values,values[1:])]

 for x in (degree_cap+1,-1):
  assert tuple(f(x)for f in P)==determinant_at(x)
 def di(k,v):
  # Exact integer quotient, in reversed coefficient order, with divide-and-
  # conquer triangular solves. No large rational inverse series is formed.
  n=qdeg(k);m=qdeg(v);size=n-m+1;assert size>=1
  ct=gcd(*(int(f.content())for f in v))
  assert ct!=0 and all(int(f.content())%ct==0 for f in k)
  if ct!=1:
   k=tuple(p//ct for p in k);v=tuple(p//ct for p in v)
  rk,rv=qrv(k,n),qrv(v,m)
  ep=fmpq_poly([179685,0,-990,0,1])
  lead=fmpq_poly([a[0]for a in rv]);g,u,_=lead.xgcd(ep);assert g.degree()==0
  b=(u/g[0])%ep
  M=lcm(*(int(b[j].denominator)for j in range(4)))
  Inv=tuple(fmpz_poly([int(M*b[j])])for j in range(4))
  def solve(a,d):
   if d==1:
    c=qm(qtr(a,1),Inv)
    assert all(y[0]%M==0 for y in c)
    return tuple(fmpz_poly([y[0]//M])for y in c)
   h=d//2
   x=solve(qtr(a,h),h)
   rr=qsub(a,qtr(qm(qtr(rv,d),x),d))
   assert all(y.truncate(h)==0 for y in rr)
   y=solve(tuple(p.right_shift(h)for p in rr),d-h)
   return qadd(x,tuple(p.left_shift(h)for p in y))
  quotient=qrv(solve(qtr(rk,size),size),size-1)
  assert qm(quotient,v)==k
  return quotient

 lp=powQ(A[-1],n-m)
 Q0=di(P,lp)
 assert qdeg(P)==596 and qdeg(Q0)==532
 J=C2.from_dict({(j,0,0,i):int(c)for j,v in enumerate(Q0)for i,c in enumerate(v.coeffs())if c!=0})


 return J

from flint import fmpq_mpoly_ctx,fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpq_poly
from math import prod
from collections import Counter
p=1697;FP=fmpz_mod_poly_ctx(p)
def field_model(midpoint):
 C2=fmpq_mpoly_ctx.get(('alpha','t','y','S'))
 aa,tt,yy,ss=C2.gens();nil=C2.constant(0)
 ee=aa if midpoint else aa**4-990*aa*aa+179685
 re=lambda a:a%ee
 eta=fmpq(1,2) if midpoint else (aa+33)/66
 p0=[-1,20,-120,300,-330,132]
 pc=[re(C2.constant(sum(p0[i]*eta**(i-1-j)for i in range(j+1,6)))) if midpoint else re(sum(p0[i]*eta**(i-1-j)for i in range(j+1,6))) for j in range(5)]
 P=lambda x:sum((c*x**i for i,c in enumerate(pc)),nil)
 T2=lambda x:3*x*x-15*x+20
 B2=lambda x:-3*ss*ss+2*ss*x+11*ss-5*x-10
 Zj=yy*(yy-2)*(2*yy-5)-ss*T2(yy)
 def dv(a,b):
  q,e=divmod(a,b);assert re(e)==0
  return re(q)
 K=dv(8*P(tt*ss)-ss*ss*T2(ss)*P(2*tt),ss-2)
 R=dv(dv(8*ss*B2(yy)*P(tt*yy)-yy*yy*T2(ss)*Zj*P(2*tt),yy-2)-ss*B2(ss)*K,yy-ss)
 qP=lambda f:C2.from_dict({(0,0,a[0],a[2]):b for a,b in f.to_dict().items()})
 a,b,c,d=map(qP,gs)
 M=re((tt*a+eta*b)*P(2*tt)+(tt-eta)*c*P(tt)+(tt*yy-eta)*d*P(tt*yy))
 assert M%(yy-1)==0 and M%(yy-2)==0
 cT=lambda a,j:C2.from_dict({(i,0,y,s):v for (i,t,y,s),v in a.to_dict().items()if t==j})
 lck=cT(K,4)
 assert lck.degrees()[0]==0
 ck=M.compose(aa,tt,ss,ss)
 while ck!=0 and ck.degrees()[1]>=4:
  j=ck.degrees()[1];ck=re(ck-dv(cT(ck,j),lck)*tt**(j-4)*K)
 assert ck==0
 M=re(M//((yy-1)*(yy-2)*(yy-ss)))
 D=re(K.resultant(R,'t'));E=re(K.resultant(M,'t'))
 assert D.degrees()[1:]==(0,12,20) and E.degrees()[1:]==(0,8,31)
 A=0 if midpoint else (66*216-33)%p
 er=849 if midpoint else 216
 CC=fmpz_mod_mpoly_ctx.get(('t','y','S'),modulus=p)
 fp=lambda a:int(a.numerator)*pow(int(a.denominator),-1,p)%p
 def modr(P):
  out={}
  for (a,t,y,s),v in P.to_dict().items():
   k=(t,y,s);out[k]=(out.get(k,0)+fp(v)*pow(A,a,p))%p
  return CC.from_dict(out)
 if not midpoint:assert (A**4-990*A*A+179685)%p==0 and (4*A**3-1980*A)%p!=0
 G0=qP(Ga)
 fmod=[-12,50,-39,9]
 assert len(fmpq_poly(fmod).factor()[1])==1
 XF=FP(fmod)
 assert XF(1688)==0 and XF.derivative()(1688)!=0 and 1688 not in (0,1,2,4)
 J=re(D.resultant(E,'y'))if midpoint else quartic_projection(C2,D,E)
 assert J.degrees()[1:]==(0,0,532)
 Jg=dv(re(D.resultant(G0,'y')),ss**12*(ss-3)**4*(ss-2)**4*(3*ss-5)**4*(9*ss*ss-46*ss+60)**4)
 assert Jg.degrees()[1:]==(0,0,40)
 G=ss**48*(ss-1)**49*(ss-4)**4*(3*ss*ss-6*ss-4)
 JV=dv(J,G)
 assert G.degrees()[3]==103 and JV.degrees()[3]==429
 return (C2,aa,tt,yy,ss,re,K,R,M,D,E,G0,J,Jg,G,JV,modr,CC,er)

def literal_origin_pair_next(p,eta,F,Z,t,S,y):
 from itertools import permutations,combinations
 from math import prod
 iv=lambda x:pow(int(x)%p,-1,p)
 z,u=Z.gen(),F(0)
 D5=[-1,20,-120,300,-330,132]
 pc=[F(sum(D5[i]*pow(eta,i-1-j,p)for i in range(j+1,6)))for j in range(5)]
 P=lambda x:sum((v*x**i for i,v in enumerate(pc)),u)
 FF=lambda x:x*sum((F(v)*x**i for i,v in enumerate(D5)),u)
 if t==0 or P(2*t)==0:return ('scale guards',)
 if y in (0,1,2,S) or S in (0,1,2):return ('old clock',)
 Xi=9*S**3-39*S*S+50*S-12
 T=3*S*S-15*S+20
 Gm=(-9*S**3+21*S*S+8*S-20)*y+(6*S*S-18*S+8)*y*y+18*S**3-66*S*S+60*S
 if Xi==0:return ('Xi zero in residue',)
 B=lambda x,v:[x,x*x,x**3,v,x**4+iv(5)*(x-1)*v]
 g=lambda x,v:[iv(2)*(x*x-v),iv(3)*(x**3-v),iv(4)*(x**4+(x-2)*v),(1-x)*v,iv(5)*(x**5+(x*x+x-3)*v)]
 xo=[F(1),F(2),F(2),S,S];vo=[F(1),F(-4),u,S*S*(2-S),u]
 wo=[u,u,F(-4)*iv(3),S*S*(S-1)*(3*S-7)*iv(3),-S**3*T*iv(12)]
 mat=[list(a)+[F(int(i==j))for j in range(5)]for i,a in enumerate(zip(*(B(a,b)for a,b in zip(xo,vo))))]
 for i in range(5):
  j=next(k for k in range(i,5)if mat[k][i]!=0)
  mat[i],mat[j]=mat[j],mat[i];q=mat[i][i];mat[i]=[h/q for h in mat[i]]
  for j in range(5):
   if i!=j:
    q=mat[j][i];mat[j]=[a-q*b for a,b in zip(mat[j],mat[i])]
 inv=[row[5:]for row in mat]
 dp=lambda a,b:sum((a0*b0 for a0,b0 in zip(a,b)),u)
 fit=lambda v:[dp(v,a)for a in zip(*inv)]
 D=fit([(x-1)*v for x,v in zip(xo,vo)])
 W0=lambda x,v:dp(D,g(x,v))
 Wm=lambda x:-F(2)*iv(3)*x*P(t*x)/P(2*t)
 v9=y*Gm/Xi;w8=W0(u,F(1));w9=W0(y,v9);w10=Wm(y)
 th=F(eta)/t;nu=-F(3)*iv(2)*t*t*P(2*t)
 px=[u,F(1),F(2),S];pv=[F(1),F(1),F(-4),vo[3]];pw=[w8,wo[0],wo[1],wo[3]]
 ma=sum(((FF(t*x)-nu*(x-th)*w)/v*prod((y-a)/(x-a)for a in px if a!=x)for x,v,w in zip(px,pv,pw)),u)
 if FF(t*y)!=v9*ma+nu*(y-th)*w9:return ('raw residual',)
 ww=[(u,F(1),w8),(y,v9,w9),(y,u,w10)]
 old=[fit(a)for a in [[x**5 for x in xo],[x*x*v for x,v in zip(xo,vo)],wo]]
 sc=lambda i,a:iv(6)*a**6 if i==0 else u
 L=[]
 for i,c in enumerate(old):
  a=(dp(c,g(F(2),u))-sc(i,F(2)))/wo[2]
  b=(dp(c,g(S,u))-sc(i,S))/wo[4]
  L.append(((S-z)*a+(z-2)*b)/(S-2))
 dv=[(x-1)*v-dp(D,B(x,v))for x,v,w in ww]
 assert dv[0]==0
 m=[]
 for i,c in enumerate(old):
  cols=[(x**5,x*x*v,w)[i]-dp(c,B(x,v))-L[i]*d for (x,v,w),d in zip(ww,dv)]
  m.append(cols+[dp(c,g(z,u))-sc(i,z)-L[i]*W0(z,u)])
 m.append([Z([d])for d in dv]+[W0(z,u)-Wm(z)])
 det=lambda M:sum(((-1)**sum(a>b for i,a in enumerate(v)for b in v[i+1:])*prod(M[i][j]for i,j in enumerate(v))for v in permutations(range(len(M)))),Z([]))
 for inds in combinations(range(4),3):
  if det([[m[i][j]for j in (0,1,3)]for i in inds])(y)!=0:return ('clean10 failure',)
 pr=F(1-eta);Fl=FF(1-z);assert Fl%(z-pr)==0;F0=Fl//(z-pr)
 lb=sum((Fl[i]*sum((z**(i-j-1)*iv(j+1)for j in range(i)),Z([]))for i in range(1,7)),Z([]))-(Fl-1)//z*iv(42)
 E4=(z-1)*(z-1+2*t)*(z-1+S*t)*(z-1+t*y)
 a=z*z*(z-pr)*lb*E4%F0;b=z*a%F0;c=z*b%F0
 vv=lambda f,i:f[i]if i<=f.degree()else u
 w=vv(a,3)*vv(b,4)-vv(a,4)*vv(b,3)
 if w==0:return ('Cauchy pole',)
 h1=(vv(a,3)*vv(c,4)-vv(a,4)*vv(c,3))/w
 h0=(vv(b,3)*vv(c,4)-vv(b,4)*vv(c,3))/w
 H=((1-t*z)**2-h1*(1-t*z)+h0)/(t*t)
 return ('clean11 gcd',H.gcd(det(m)).degree())

def replay_field(midpoint):
 C2,aa,tt,yy,ss,re,K,R,M,D,E,G0,J,Jg,G,JV,modr,CC,er=field_model(midpoint)
 sf=lambda f:FP([int(f.to_dict().get((0,0,j),0))for j in range(f.degrees()[2]+1)])
 cf=lambda f:FP([int(f.to_dict().get((j,0,0),0))for j in range(f.degrees()[0]+1)])
 dx,ex,kx,rx,mx,gx=map(modr,(D,E,K,R,M,G0))
 jc=sf(modr(J));jc2=sf(dx.resultant(ex,'y'))
 assert jc.degree()==532 and jc2.degree()==532 and jc.monic()==jc2.monic()
 gm=sf(modr(G));gv=sf(modr(JV));gf=sf(modr(Jg))
 assert gm.degree()==103 and gv.degree()==429 and gf.degree()==40
 assert gv.gcd(gm).degree()==0 and gf.gcd(gf.derivative()).degree()==0
 assert gv%gf==0
 jo=gv//gf
 assert jo.degree()==389 and jo.gcd(jo.derivative()).degree()==0 and jo.gcd(gf).degree()==0
 print('host residue',er,': exact degree 532, old factors 103, Gamma factor 40, ordinary residual 389',flush=True)
 mx_s=CC.gens()[2]
 rvar=CC.gens()[1];tvar=CC.gens()[0]
 ks,rs,gs0=[f.compose(tvar,rvar,CC.constant(1688))for f in (kx,rx,gx)]
 assert ks.degrees()[0]==4 and gs0.degrees()[1]==2
 assert cf(ks).gcd(cf(gs0.resultant(rs,'y'))).degree()==0
 print('host residue',er,': true Xi=0 case excluded at the cubic field place',flush=True)
 s4=C2.constant(4)
 special=[re(f.compose(aa,tt,yy,s4))for f in (K,R,M)]
 assert [f.degrees()[1]for f in special]==[3,4,5]
 aa4,bb4=[re(special[0].resultant(f,'t'))for f in special[1:]]
 def yf(f):
  return FP([int(f.to_dict().get((0,j,0),0))for j in range(f.degrees()[1]+1)])
 a4,b4=map(lambda f:yf(modr(f)),(aa4,bb4))
 assert max(a4.degree(),b4.degree())==max(aa4.degrees()[2],bb4.degrees()[2]) and a4.gcd(b4).degree()==0
 print('host residue',er,': numeric S=4 uses the true cubic inlet',flush=True)
 q2=3*ss*ss-6*ss-4
 assert all(re(f.compose(aa,tt,2-ss,ss)%q2)==0 for f in (D,E))
 assert all(re(f.compose(aa,C2.constant(0),2-ss,ss)%q2)==0 for f in (K,R,M))
 qf=sf(modr(q2))
 assert qf.monic()==FP([-818,1])*FP([-881,1])
 for sv in (818,881):
  a,b=[yf(f.compose(tvar,rvar,CC.constant(sv)))for f in (dx,ex)]
  assert a.degree()==12 and a.gcd(b)==FP([sv-2,1])
  Y=CC.constant(2-sv)
  tp=[cf(f.compose(tvar,Y,CC.constant(sv)))for f in (kx,rx,mx)]
  assert tp[0].degree()==4 and tp[0].gcd(tp[1]).gcd(tp[2])==FP.gen()
 print('host residue',er,': quadratic-scale exact y=2-S witness forces t=0',flush=True)
 def local(F,Z,S,f,j,y=None):
  v=[F(0)for _ in range(f.degrees()[j]+1)]
  for a,c in f.to_dict().items():
   i,k,l=a
   z=F(int(c))*S**l
   if y is not None:z*=y**k
   v[a[j]]+=z
  return Z(v)
 hits=0
 for fol,mu in gf.factor()[1]:
  assert mu==1
  F=fq_default_ctx(modulus=fol,var='s');Z=fq_default_poly_ctx(F);S=F.gen()
  dp,ep,gp=[local(F,Z,S,f,1)for f in (dx,ex,gx)]
  yg=dp.gcd(gp)
  assert dp.degree()==12 and gp.degree()==2 and yg.degree()==1 and dp.gcd(ep)==yg
  y=-yg[0]/yg[1]
  assert S not in (0,1,2,4) and y not in (0,1,2,S)
  assert 9*S**3-39*S*S+50*S-12!=0 and -3*S*S+2*S*y+11*S-5*y-10!=0
  assert local(F,Z,S,kx,0,y).degree()==4
  hits+=fol.degree()
 assert hits==40
 print('host residue',er,': 40 Gamma-scale witnesses give exactly zero actual raw9 amplitude',flush=True)
 hits=Counter()
 for fol,mu in jo.factor()[1]:
  assert mu==1
  F=fq_default_ctx(modulus=fol,var='s');Z=fq_default_poly_ctx(F);S=F.gen()
  dp,ep=[local(F,Z,S,f,1)for f in (dx,ex)]
  yg=dp.gcd(ep)
  assert dp.degree()==12 and yg.degree()==1
  y=-yg[0]/yg[1]
  kp,rp,mp=[local(F,Z,S,f,0,y)for f in (kx,rx,mx)]
  assert kp.degree()==4
  tg=kp.gcd(rp).gcd(mp)
  if tg.degree()==0:
   hits['t']+=fol.degree()
   continue
  assert tg.degree()==1
  t=-tg[0]/tg[1]
  assert literal_origin_pair_next(p,er,F,Z,t,S,y)==('clean11 gcd',0)
  hits['clean11']+=fol.degree()
 assert hits=={'t':327,'clean11':62}
 print('host residue',er,': 327 ordinary t rejections and 62 true clean11 rejections',flush=True)
assert all(isqrt(v)**2!=v for v in (990**2-4*179685,179685))
for midpoint in (True,False):replay_field(midpoint)
