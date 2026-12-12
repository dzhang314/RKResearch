# Four nonmidpoint hosts: complete distinct nonzero raw pair exclusion.
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
_pinned=Path(__file__).resolve().parent.parent / "erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-midpoint-clean-seven-two-nonzero-raw-exit" / "replay.py"
with redirect_stdout(StringIO()):
 _bd=run_path(str(_pinned))
globals().update({n:v for n,v in _bd.items()if not n.startswith('__')})

from flint import fmpq_mpoly_ctx,fmpz_mpoly_ctx
from time import monotonic
C2=fmpq_mpoly_ctx.get(('alpha','t','y','S'))
aa,tt,yy,ss=C2.gens();nil=C2.constant(0)
ee=aa**4-990*aa*aa+179685
re=lambda x:x%ee
h0=(aa+33)/66
q0=[-1,20,-120,300,-330,132]
h=[re(sum(q0[i]*h0**(i-1-j)for i in range(j+1,6)))for j in range(5)]
P=lambda z:sum((a*z**i for i,a in enumerate(h)),nil)
T=lambda z:3*z*z-15*z+20
B=lambda z:-3*ss*ss+2*ss*z+11*ss-5*z-10
Z0=yy*(yy-2)*(2*yy-5)-ss*T(yy)
def dv(a,b):q,e=divmod(a,b);assert re(e)==0;return re(q)
K=dv(8*P(tt*ss)-ss*ss*T(ss)*P(2*tt),ss-2)
R=dv(dv(8*ss*B(yy)*P(tt*yy)-yy*yy*T(ss)*Z0*P(2*tt),yy-2)-ss*B(ss)*K,yy-ss)
qP=lambda f:C2.from_dict({(0,0,a[3],a[2]):b for a,b in f.to_dict().items()})
a,b,c,*A=map(qP,marker_coefficients)
M=re(a*(tt-h0)*P(tt)+(b*tt+c*h0)*P(2*tt)+sum((h[j]*tt**j*(tt*A[j]+h0*A[j+5])for j in range(5)),nil))
cp=lambda p,j:C2.from_dict({(e[0],0,e[2],e[3]):a for e,a in p.to_dict().items()if e[1]==j})
mk=cp(K,4);Mr=M
while Mr.degrees()[1]>=4:
 n=Mr.degrees()[1];Mr=re(mk*Mr-cp(Mr,n)*tt**(n-4)*K)
up=C2.from_dict({(0,*ij):v for ij,v in pp.to_dict().items()})
Mc=dv(Mr,up)
assert [f.degrees()for f in (K,R,M,Mc)]==[(3,4,0,3),(3,4,3,5),(3,5,18,43),(3,3,3,9)]
t0=monotonic()
D=re(K.resultant(R,'t'))
assert D.degrees()==(3,0,12,20)
E=dv(re(K.resultant(Mc,'t')),(ss-4)**3*ss**6)
assert E.degrees()==(3,0,12,36)
print('quartic exact t projections have bidegrees (12,20) and (12,36)',flush=True)
# The full outer norm is a separate bounded computation.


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
assert len(A)==len(B)==n+1
degree_cap=n*(D.degrees()[3]+E.degrees()[3])
assert degree_cap==672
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
assert qdeg(P)==656
for x in (degree_cap+1,-1):
 assert tuple(f(x)for f in P)==determinant_at(x)
J=C2.from_dict({(j,0,0,i):int(c)for j,v in enumerate(P)for i,c in enumerate(v.coeffs())if c!=0})

assert J.degrees()==(3,0,0,656)
f=ss**80*(ss-1)**3*(3*ss*ss-6*ss-4)**3*(ss-4)**7*(ss-3)**16*(ss-2)**16*(3*ss-5)**16*(9*ss*ss-46*ss+60)**16
Vproj=dv(J,f)
assert f.degrees()==(0,0,0,176) and Vproj.degrees()==(3,0,0,480)
print('quartic exact scale norm degree 656: guarded divisor 176 and residual 480',flush=True)

S4=C2.constant(4);special4=lambda f:re(f.compose(aa,tt,yy,S4))
K4,R4,M4=map(special4,(K,R,M))
assert [f.degrees()[1]for f in (K4,R4,M4)]==[3,4,4]
D4=re(K4.resultant(R4,'t'));E4=re(K4.resultant(M4,'t'))
assert D4.degrees()==(3,0,9,0) and E4.degrees()==(3,0,54,0)
P1697=1697;EH=216;A=((66*EH-33)%P1697);assert (A**4-990*A*A+179685)%P1697==0
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
PF=fmpz_mod_poly_ctx(P1697)
fp=lambda c:int(c.numerator)*pow(int(c.denominator),-1,P1697)%P1697
def im4(f):
 points=[0 for i in range(f.degrees()[2]+1)]
 for (i,j,y,g),c in f.to_dict().items():
  assert j==g==0
  points[y]=(points[y]+fp(c)*pow(A,i,P1697))%P1697
 return PF(points)
D4m,E4m=map(im4,(D4,E4))
assert max(D4m.degree(),E4m.degree())==max(D4.degrees()[2],E4.degrees()[2]) and D4m.gcd(E4m).degree()==0
print('quartic special S=4 true cubic t equation excludes every y',flush=True)
for z,h in ((C2.constant(3),(yy-4)**4),(C2.constant(fmpq(5,3)),yy**4)):
 V=[f.compose(aa,tt,yy,z)for f in (D,E)]
 assert all(f%h==0 for f in V)
 a,b=map(im4,V)
 assert max(a.degree(),b.degree())==12 and a.gcd(b)==im4(h).monic()
print('quartic special S=3 and 5/3: actual y=4 and y=0',flush=True)
qq=3*ss*ss-6*ss-4;Yh=yy**3-(ss+5)*yy**2/2+(ss-fmpq(2,3))*yy+(ss+4)/3
def ydmod(a,b):
 a=a%qq;b=b%qq
 while a!=0 and a.degrees()[2]>=b.degrees()[2]:
  j=a.degrees()[2];k=b.degrees()[2]
  c=C2.from_dict({(i,t,0,k0):v for (i,t,j0,k0),v in a.to_dict().items()if j0==j})
  a=(a-c*yy**(j-k)*b)%qq
 return a
assert all(ydmod(x,Yh)==0 for x in (D,E))
o=C2.constant(0)
assert K.compose(aa,o,yy,ss)%qq==0
assert all(ydmod(f.compose(aa,o,yy,ss),Yh)==0 for f in (R,M))
def fp_YS(f,S):
 points=[0 for j in range(f.degrees()[2]+1)]
 for (i,j,k,l),c in f.to_dict().items():
  assert j==0
  points[k]=(points[k]+fp(c)*pow(A,i,P1697)*pow(S,l,P1697))%P1697
 return PF(points)
qs=PF([-4,-6,3]);assert qs.monic()==PF([-818,1])*PF([-881,1])
for sval in (818,881):
 dp,ep=[fp_YS(f,sval)for f in (D,E)]
 yp=fp_YS(Yh,sval)
 assert max(dp.degree(),ep.degree())==12 and dp.gcd(ep)==yp.monic() and yp.degree()==3
 count=0
 for pp,mu in yp.factor()[1]:
  F=fq_default_ctx(modulus=pp,var='y');Z=fq_default_poly_ctx(F);Y=F.gen()
  def im(f):
   points=[F(0)for i in range(f.degrees()[1]+1)]
   for (i,j,k,l),c in f.to_dict().items():points[j]+=F(fp(c)*pow(A,i,P1697)*pow(sval,l,P1697)%P1697)*Y**k
   return Z(points)
  k,r,m=map(im,(K,R,M))
  assert k.degree()==4 and k.gcd(r).gcd(m)==Z.gen()
  count+=pp.degree()
 assert count==3
print('quartic quadratic artifact: six y residue conjugates force the original exact t=0 witness',flush=True)

from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from collections import Counter
def quartic_residue(p,eta):
 A=(66*eta-33)%p
 assert (A**4-990*A*A+179685)%p==0 and (4*A**3-1980*A)%p!=0
 Fp=fmpz_mod_poly_ctx(p);fm=fmpz_mod_mpoly_ctx.get(('t','y','S'),modulus=p)
 tt,yy,ss=fm.gens()
 def fp(c):return int(c.numerator)*pow(int(c.denominator),-1,p)%p
 def modquad(P):
  out={}
  for (a,t,y,s),v in P.to_dict().items():
   k=(t,y,s);out[k]=(out.get(k,0)+fp(v)*pow(A,a,p))%p
  return fm.from_dict(out)
 def sc(P):
  return Fp([int(P.to_dict().get((0,0,j),0))for j in range(P.degrees()[2]+1)])
 df,ef,kf,rf,mf=map(modquad,(D,E,K,R,M))
 JS=sc(df.resultant(ef,'y'))
 Sx=Fp.gen()
 G=Sx**80*(Sx-1)**3*(Sx-2)**16*(Sx-3)**16*(Sx-4)**7*(3*Sx-5)**16*(9*Sx*Sx-46*Sx+60)**16*(3*Sx*Sx-6*Sx-4)**3
 assert JS.degree()==656 and JS%G==0
 ex=sc(modquad(J));vf=sc(modquad(Vproj))
 assert ex.degree()==656 and ex.monic()==JS.monic()
 assert vf.degree()==480
 jd=JS//G
 assert jd.degree()==480 and jd.monic()==vf.monic()
 assert jd.gcd(G).degree()==0 and jd.gcd(jd.derivative()).degree()==0
 def local(F,Z,S,f,j,y=None):
  v=[F(0)for _ in range(f.degrees()[j]+1)]
  for a,c in f.to_dict().items():
   i,k,l=a
   z=F(int(c))*S**l
   if y is not None:z*=y**k
   v[a[j]]+=z
  return Z(v)
 cnt=Counter()
 for sf,mu in jd.factor()[1]:
  F=fq_default_ctx(modulus=sf,var='S');Z=fq_default_poly_ctx(F);S=F.gen()
  dp,ep=[local(F,Z,S,f,1)for f in (df,ef)]
  yq=dp.gcd(ep)
  if max(dp.degree(),ep.degree())!=12 or yq.degree()!=1:
   raise AssertionError(('y leader or gcd',dp.degree(),ep.degree(),yq.degree()))
  y=-yq[0]/yq[1]
  kt,rt,mt=[local(F,Z,S,f,0,y)for f in (kf,rf,mf)]
  tg=kt.gcd(rt).gcd(mt)
  assert kt.degree()==4 and mu==1
  if tg.degree()==0:
   cnt['no t']+=sf.degree();continue
  assert tg.degree()==1
  t=-tg[0]/tg[1]
  def evalsrc(f,sigma=F(0)):
   return sum((F(fp(c))*sigma**a[0]*S**a[2]*y**a[3]for a,c in f.to_dict().items()),F(0))
  assert evalsrc(jp1)!=0
  st=-evalsrc(jp0)/evalsrc(jp1)
  assert evalsrc(Rmap.d,st)!=0 and evalsrc(Pmap.d,st)!=0
  Rr=evalsrc(Rmap.n,st)/evalsrc(Rmap.d,st);Pr=evalsrc(Pmap.n,st)/evalsrc(Pmap.d,st)
  out=literal_clean_next(p,eta,F,Z,t,S,y,Rr,Pr)
  cnt[out]+=sf.degree()
  assert out==('clean11 gcd',0)
 assert cnt=={'no t':372,('clean11 gcd',0):108}
 print('quartic ordinary 480: the 372 original t-gcd failures and 108 clean11 failures exhaust the residue',flush=True)
 return cnt
quartic_residue(1697,216)
