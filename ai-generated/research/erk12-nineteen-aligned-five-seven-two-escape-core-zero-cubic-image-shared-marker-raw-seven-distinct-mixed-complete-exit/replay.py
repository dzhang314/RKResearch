
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
_fixed=Path(__file__).resolve().parent.parent / "erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-raw-seven-distinct-mixed-clock-recovery" / "replay.py"
with redirect_stdout(StringIO()):
 _raw=run_path(str(_fixed))
globals().update({n:v for n,v in _raw.items()if not n.startswith('__')})

MC=[]
for j in range(5):
 for w in (x,-sp.S.One):
  w1=w.subs(x,1);w2=w.subs(x,2);wb=w.subs(x,b)
  L=(2-x)*w1-(x-1)*w2*2**j/2
  HH=sp.cancel(-(w*(x**(j+1)+q(3,2)*2**j*wh)-harm*L)/(x*(x-1)*(x-2)))
  hp=sp.Poly(HH,x)
  assert hp.degree()<=3
  p0,p1,p2,p3=[hp.nth(k)for k in range(4)]
  r0=p0-h*p2-e*h*p3;r1=p1+e*p2+(e*e-h)*p3
  UV=sp.cancel(((e*(e-2)-h-b*(e-2))*r0+h*(e-2-b)*r1)/(h*(4-2*e+h)))
  G1=sp.cancel((wb*(b**(j+1)+q(3,2)*2**j*W.subs({x:b,v:Vb}))-Vb*(L.subs(x,b)+(b-1)*(b-2)*UV)).subs(sub,simultaneous=True))
  MC.append(sp.factor(G1))
LC=sp.lcm([sp.denom(f)for f in MC],a,b)
np=[sp.cancel(f*LC)for f in MC]
g=sp.gcd(np,a,b)

np=[sp.cancel(f/g)for f in np]
pols=[sp.Poly(f,b)for f in np]
n=max(f.degree()for f in pols)
mcs=[sp.expand(sum(f.nth(k)*(-PC)**k*PB**(n-k)for k in range(f.degree()+1)))for f in pols]
c0=sp.gcd(mcs,a,y)


# Check the two exact content cancellations against physical guards.
Hstar=a**2*b**2+a**2*b-8*a**2-7*a*b**2+8*a*b+20*a+12*b**2-28*b
assert sp.cancel(Hstar-b**-1*(a-2)**2*db)==0
assert sp.cancel(LC/(8*a*(a-2)**4)).is_Rational and sp.cancel(g/((b-2)*Hstar)).is_Rational
assert sp.cancel(c0/(a-2)).is_Rational
marks=[sp.cancel(f/c0)for f in mcs]

assert n==3 and all(sp.Poly(f,a,y).degree_list()==(11,9)for f in marks)
for yy0 in ((4*a-10)/(a-3),a/(a-2)):
 assert sp.cancel((-PC/PB).subs(y,yy0)-a)==0
for yy0 in (-1,3):
 assert sp.cancel((-PC/PB).subs({a:1,y:yy0})-1)==0
QQ=3*a*y-8*a-8*y+20
whf=sp.factor(PB*y+PC)
cm=sp.cancel(whf/(y*(y-a)*(3*a*y-9*a-8*y+22)*QQ))
assert cm.is_Rational and cm!=0
assert sp.rem(sp.numer(sp.cancel(W10-W.subs({x:y,v:0}))),QQ,y)==0
print('exact raw marker and clean-pair witness identities on the recovered last-raw clock',flush=True)

def quartic_outer(C,D,E):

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

 A0,B0=coeffy(D),coeffy(E)
 def prim(H):
  h=gcd(*(int(f.content())for a in H for f in a))
  assert h!=0
  return [tuple(f//h for f in a)for a in H]
 A0,B0=prim(A0),prim(B0)
 n,m=len(A0)-1,len(B0)-1
 assert n==12 and m==24
 cap=m*D.degrees()[3]+n*E.degrees()[3]
 assert cap==852
 Palpha=fmpq_poly([179685,0,-990,0,1])
 zero=tuple(fmpz(0)for i in range(4));one=(fmpz(1),*zero[1:])
 def inv(a):
  abar=(a[0],-a[1],a[2],-a[3])
  f=qm(a,abar)
  assert f[1]==f[3]==0
  e0,e1=f[0],f[2]
  d=e0*e0+990*e0*e1+179685*e1*e1
  assert d!=0
  v=qm(abar,(e0+990*e1,fmpz(0),-e1,fmpz(0)))
  content=gcd(int(d),*(int(x)for x in v))
  return tuple(x//content for x in v),d//content
 def quo(a,b):
  v,d=inv(b);z=qm(a,v)
  assert all(c%d==0 for c in z)
  return tuple(c//d for c in z)
 def quo_poly(a,b):
  if not a:return []
  v,d=inv(b)
  oo=[]
  for x in a:
   z=qm(x,v)
   assert all(c%d==0 for c in z)
   oo.append(tuple(c//d for c in z))
  return oo
 def powN(a,s):
  b=one
  while s:
   if s&1:b=qm(a,b)
   s//=2
   if s:a=qm(a,a)
  return b
 def trim(a):
  while a and a[-1]==zero:a.pop()
  return a
 def prem(a,b):
  a=list(a);n,m=len(a)-1,len(b)-1
  d=n-m+1;c=b[-1]
  while a and len(a)>m:
   k=len(a)-1-m;v=a[-1];d-=1
   a=[qm(x,c)for x in a]
   for j,u in enumerate(b):a[j+k]=qsub(a[j+k],qm(v,u))
   trim(a)
  cc=powN(c,d)
  return [qm(x,cc)for x in a]
 def actual_resultant(a,b):
  n,m=len(a)-1,len(b)-1
  if n<0 or m<0:return zero
  sg=(-1)**(n*m)if n<m else 1
  if n<m:a,b=b,a;n,m=m,n
  d=n-m
  h=[qscale((-1)**(d+1),x)for x in prem(a,b)]
  lc=b[-1];c=qscale(-1,powN(lc,d))
  while h:
   k=len(h)-1
   a,b,m,d=b,h,k,m-k
   beta=qscale(-1,qm(lc,powN(c,d)))
   h=quo_poly(prem(a,b),beta)
   lc=b[-1]
   c=quo(powN(qscale(-1,lc),d),powN(c,d-1)) if d>1 else qscale(-1,lc)
  return qscale(-sg,c)if len(b)==1 else zero
 def formal_resultant(k):
  a=trim([tuple(f(k)for f in co)for co in A0])
  b=trim([tuple(f(k)for f in co)for co in B0])
  if not a or not b:return zero
  r,s=n+1-len(a),m+1-len(b)
  if r and s:return zero
  v=actual_resultant(a,b)
  if r:v=qscale((-1)**(r*m),qm(v,powN(b[-1],r)))
  if s:v=qm(v,powN(a[-1],s))
  return v
 values=[]
 for j in range(cap+1):
  values.append(formal_resultant(j))
  if j%213==0:print('mixed quartic exact scale evaluations',j,flush=True)
 Jv=tuple(fmpz_poly()for i in range(4));basis=fmpz_poly([1]);fac=fmpz(1)
 for j in range(cap+1):
  z=values[0];assert all(q%fac==0 for q in z)
  Jv=qadd(Jv,tuple((q//fac)*basis for q in z))
  fac*=j+1;basis*=fmpz_poly([-j,1])
  values=[qsub(b,a)for a,b in zip(values,values[1:])]
 assert qdeg(Jv)==852
 assert all(tuple(f(k)for f in Jv)==formal_resultant(k)for k in (-1,cap+1))
 J=C.from_dict({(j,0,0,i):int(c)for j,a in enumerate(Jv)for i,c in enumerate(a.coeffs())if c!=0})

 return J
def model(midpoint):

 from flint import fmpq_mpoly_ctx,fmpq,fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
 from collections import Counter
 C=fmpq_mpoly_ctx.get(('alpha','t','y','a'))
 al,Tt,Y,A=C.gens();ee=al if midpoint else al**4-990*al*al+179685
 re=lambda f:f%ee
 p0=[-1,20,-120,300,-330,132];eta=fmpq(1,2)if midpoint else (al+33)/66
 vv=[re(C.constant(sum(p0[i]*eta**(i-1-j)for i in range(j+1,6))))if midpoint else re(sum(p0[i]*eta**(i-1-j)for i in range(j+1,6))) for j in range(5)]
 P=lambda x:sum((c*x**j for j,c in enumerate(vv)),C.constant(0))
 AA=3*A*A-15*A+20; B0=(A*A-10*A+20)*Y+4*A*A-10*A
 LL=lambda x:x*x-6*x+10
 def dv(f,g):
  h,r=divmod(f,g);assert re(r)==0
  return re(h)
 K=dv(8*P(Tt*A)-A*A*AA*P(2*Tt),A-2)
 R=dv(dv(8*B0*P(Tt*Y)-Y**3*AA*LL(Y)*P(2*Tt),Y-2)-A*LL(A)*K,Y-A)
 cv=lambda f:C.from_dict({(0,0,j,i):fmpq(str(c))for (i,j),c in sp.Poly(f,a,y).terms()})
 mc=list(map(cv,marks))
 M=re(sum((vv[j]*Tt**j*(Tt*mc[2*j]+eta*mc[2*j+1])for j in range(5)),C.constant(0)))
 cp=lambda f,i:C.from_dict({(l,0,y,a):v for (l,t,y,a),v in f.to_dict().items()if t==i})
 Mr=M
 while Mr.degrees()[1]>=4:
  n=Mr.degrees()[1];Mr=re(cp(K,4)*Mr-cp(Mr,n)*Tt**(n-4)*K)
 Pc=A**3*(A-2)*(Y-A)*((A-3)*Y-4*A+10)*((A-2)*Y-A)
 Mr=dv(Mr,Pc)
 D=re(K.resultant(R,'t'));E=dv(re(K.resultant(Mr,'t')),A**4*(A-4)**6)


 assert K.degrees()[1:]==(4,0,3) and R.degrees()[1:]==(4,3,5) and M.degrees()[1:]==(5,9,11)
 assert D.degrees()[1:]==(0,12,16) and E.degrees()[1:]==(0,24,39)
 Qf=3*A*Y-8*A-8*Y+20
 Wf=re(D.resultant(Qf,'y'))
 Jq=dv(Wf,(3*A*A-6*A-4)*(2*A-5)**4*(5*A*A-28*A+40)**4)
 assert Jq.degrees()[1:]==(0,0,14)
 J=re(D.resultant(E,'y'))if midpoint else quartic_outer(C,D,E)
 assert J.degrees()[1:]==(0,0,852)
 G=A**112*(A-1)**3*(A-4)**8*(2*A-5)**64*(5*A*A-28*A+40)**32*(3*A*A-6*A-4)**4
 JV=dv(J,G)
 assert G.degrees()[3]==259 and JV.degrees()[3]==593
 return C,al,Tt,Y,A,ee,re,K,R,M,D,E,Qf,J,Jq,G,JV


def literal_mixed_clean11(p,eta,F,Z,t,a,y,b):
 from itertools import permutations,combinations
 from math import prod
 iv=lambda x:pow(x%p,-1,p)
 z=Z.gen();u=F(0);v1=F(1)
 coefficients=[-1,20,-120,300,-330,132]
 pc=[F(sum(coefficients[i]*pow(eta,i-1-j,p)for i in range(j+1,6)))for j in range(5)]
 P=lambda x:sum((v*x**i for i,v in enumerate(pc)),u)
 FF=lambda x:x*sum((F(v)*x**i for i,v in enumerate(coefficients)),u)
 T=lambda x:3*x*x-15*x+20
 f=lambda x:x*x*(2-x)
 wh=lambda x:x*x*(x-1)*(3*x-7)*iv(3)
 ell=(a-3)*(a-4)*b*b+(a*a+4*a-20)*b-8*(a*a-3*a+1)
 if any(v==0 for v in (t,P(2*t),a,a-2,b,b-1,b-2,b-a,y,y-2,y-a,ell,T(a))):return ('old guards',)
 q2=-4*(a-2)**2*(b-1)*(b-2)/ell
 h=-4*a*b*(a-2)*(b-1)/ell;e=2+(h-q2)*iv(2)
 qq=z*z-e*z+h
 def qval(x):return x*x-e*x+h
 if any(v==0 for v in (h,q2,qval(F(1)),qval(b))):return ('harmonic guards',)
 vb=f(b)-4*(b-1)*qval(b)/q2
 assert vb==b*(a-b)*(3*a*b-8*a-8*b+20)/(a-2)**2
 if vb==0:return ('vanishing raw amplitude',)
 w0=lambda x,v:(-x**3*T(x)+(14-3*x*x-3*x)*v)*iv(12)
 wclean=lambda x:-F(2)*iv(3)*x*P(t*x)/P(2*t)
 wa=w0(a,u);wb=w0(b,vb);wy=wclean(y)
 assert wa==wclean(a)
 nu=-F(3)*iv(2)*t*t*P(2*t);th=F(eta)/t
 lin=(2-z)*FF(t)-(z-1)*FF(2*t)/4
 rhs=-FF(t*z)+nu*(z-th)*wh(z)+f(z)*lin
 d,rr=divmod(rhs,z*(z-1)*(z-2))
 assert rr==0
 rem=d%qq
 m0,m1=rem[0],rem[1]
 uv=((e*(e-2)-h-b*(e-2))*m0+h*(e-2-b)*m1)/(h*q2)
 if FF(t*b)!=vb*(lin(b)+(b-1)*(b-2)*uv)+nu*(b-th)*wb:
  return ('raw marker mismatch',)
 B=lambda x,v:[x,x*x,x**3,v,x**4+iv(5)*(x-1)*v]
 g=lambda x,v:[iv(2)*(x*x-v),iv(3)*(x**3-v),iv(4)*(x**4+(x-2)*v),(1-x)*v,iv(5)*(x**5+(x*x+x-3)*v)]
 x0=[F(1),F(2),F(2)];v0=[F(1),F(-4),u];w0s=[u,u,-F(4)*iv(3)]
 def fits(first,qpoly):
  r=qpoly%qq
  return list(first)+[r[0],r[1]]
 H=B(z,f(z))
 A=[fits(v,H[j])for j,v in enumerate(zip(*(B(a,b)for a,b in zip(x0,v0))))]
 M=[list(r)+[F(int(i==j))for j in range(5)]for i,r in enumerate(A)]
 for j in range(5):
  k=next(i for i in range(j,5)if M[i][j]!=0)
  M[k],M[j]=M[j],M[k];d=M[j][j];M[j]=[a/d for a in M[j]]
  for i in range(5):
   if i!=j:
    k=M[i][j];M[i]=[a-k*b for a,b in zip(M[i],M[j])]
 ivm=[r[5:]for r in M];dp=lambda a,b:sum((x*y for x,y in zip(a,b)),u)
 fit=lambda a:[dp(a,b)for b in zip(*ivm)]
 U=fit(fits([(x-1)*v for x,v in zip(x0,v0)],(z-1)*f(z)))
 oo=[fit(fits([x**5 for x in x0],z**5)),fit(fits([x*x*v for x,v in zip(x0,v0)],z*z*f(z))),fit(fits(w0s,wh(z)))]
 sc=lambda j,x:iv(6)*x**6 if j==0 else u
 L=[]
 for j,f0 in enumerate(oo):
  La=(dp(f0,g(a,u))-sc(j,a))/wa
  L2=(dp(f0,g(F(2),u))-sc(j,F(2)))/w0s[2]
  L.append(((a-z)*L2+(z-2)*La)/(a-2))
 slots=[(a,u,wa),(b,vb,wb),(y,u,wy)]
 R0=[(x-1)*v-dp(U,B(x,v))for x,v,w in slots]
 W0=lambda x,v:dp(U,g(x,v))
 RR=[]
 for j,f0 in enumerate(oo):
  vs=[(x**5,x*x*v,w)[j]-dp(f0,B(x,v))-L[j]*d for (x,v,w),d in zip(slots,R0)]
  RR.append(vs+[dp(f0,g(z,u))-sc(j,z)-L[j]*W0(z,u)])
 RR.append([nu*(z-th)*d for d in R0]+[nu*(z-th)*W0(z,u)-FF(t*z)])
 det=lambda A:sum(((-1)**sum(a>b for i,a in enumerate(v)for b in v[i+1:])*prod(A[i][j]for i,j in enumerate(v))for v in permutations(range(len(A)))),Z([]))
 for ii in combinations(range(4),3):
  if det([[RR[i][j]for j in (0,1,3)]for i in ii])(y)!=0:return ('clean10 row mismatch',)
 pr=F(1-eta);F1=FF(1-z);assert F1%(z-pr)==0;F3=F1//(z-pr)
 Lq=sum((F1[i]*sum((z**(i-j-1)*iv(j+1)for j in range(i)),Z([]))for i in range(1,7)),Z([]))-(F1-1)//z*iv(42)
 e4=(z-1)*(z-1+2*t)*(z-1+a*t)*(z-1+y*t)
 a0=z*z*(z-pr)*Lq*e4%F3;b0=z*a0%F3;c0=z*b0%F3
 coef=lambda f,i:f[i]if i<=f.degree()else u
 k=coef(a0,3)*coef(b0,4)-coef(a0,4)*coef(b0,3)
 if k==0:return ('Cauchy degenerate',)
 A3=(coef(a0,3)*coef(c0,4)-coef(a0,4)*coef(c0,3))/k
 B3=(coef(b0,3)*coef(c0,4)-coef(b0,4)*coef(c0,3))/k
 H=((1-t*z)**2-A3*(1-t*z)+B3)/(t*t)
 return ('clean11 gcd',H.gcd(det(RR)).degree())

from flint import fmpq,fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from collections import Counter
sym_a,sym_y=a,y
def exact_replay(midpoint):
 C,al,Tt,Y,A,ee,re,K,R,M,D,E,Qf,J,Jq,G,JV=model(midpoint)
 P0=1697;eta0=849 if midpoint else 216;A0=0 if midpoint else (66*eta0-33)%P0
 FP=fmpz_mod_poly_ctx(P0);C0=fmpz_mod_mpoly_ctx.get(('t','y','a'),modulus=P0)
 tvar,yvar,avar=C0.gens()
 fp=lambda a:int(a.numerator)*pow(int(a.denominator),-1,P0)%P0
 if not midpoint:assert (A0**4-990*A0*A0+179685)%P0==0 and (4*A0**3-1980*A0)%P0!=0
 def mapq(d):
  ds={}
  for (a,t,y,s),v in d.to_dict().items():
   k=(t,y,s);ds[k]=(ds.get(k,0)+fp(v)*pow(A0,a,P0))%P0
  return C0.from_dict(ds)
 def univ(a,j):
  return FP([int(a.to_dict().get(tuple(k if i==j else 0 for i in range(3)),0))for k in range(a.degrees()[j]+1)])
 Kf,Rf,Mf,Df,Ef,Qg=map(mapq,(K,R,M,D,E,Qf))
 qj=univ(Df.resultant(Ef,'y'),2)
 jq=univ(mapq(J),2)
 assert jq.degree()==qj.degree()==852 and jq.monic()==qj.monic()
 jqa=univ(mapq(Jq),2);jv=univ(mapq(JV),2);ga=univ(mapq(G),2)
 assert jqa.degree()==14 and ga.degree()==259 and jv.degree()==593 and jv%jqa==0 and jqa.gcd(jqa.derivative()).degree()==0
 jo=jv//jqa
 assert jo.degree()==579 and jv.gcd(ga).degree()==0 and jo.gcd(jqa).degree()==0 and jo.gcd(jo.derivative()).degree()==0
 print('host residue',eta0,': exact scale norm 852, old factors 259, virtual clean factor 14, ordinary residual 579',flush=True)

 # a=4 must use its true cubic rather than the main quartic projection.
 A4=C.constant(4)
 k4,r4,m4=[f.compose(al,Tt,Y,A4)for f in (K,R,M)]
 assert [f.degrees()[1]for f in (k4,r4,m4)]==[3,4,5]
 a4,b4=[re(k4.resultant(f,'t'))for f in (r4,m4)]
 a4m,b4m=[univ(mapq(f),1)for f in (a4,b4)]
 assert max(a4m.degree(),b4m.degree())==max(a4.degrees()[2],b4.degrees()[2]) and a4m.gcd(b4m).degree()==0
 print('host residue',eta0,': true cubic at a=4 excludes every y',flush=True)

 for av,ydiv in ((fmpq(1),(Y-1)*(Y+1)*(Y-3)),(fmpq(5,2),Y**4)):
  dv=[f.compose(al,Tt,Y,C.constant(av))for f in (D,E)]
  assert all(re(f%ydiv)==0 for f in dv)
  h0,h1=[univ(mapq(f),1)for f in dv]
  assert h0.degree()==12 and h0.gcd(h1)==univ(mapq(ydiv),1).monic()
 print('host residue',eta0,': exceptional a=1 forces old clean y or old raw b; a=5/2 forces y=0',flush=True)

 q2f=3*A*A-6*A-4
 Y0=Y**3+(A-4)*Y*Y+(-2*A+fmpq(10,3))*Y+(fmpq(4,3)-fmpq(2,3)*A)
 yf=lambda f:f%q2f
 def qrem(f):
  f=yf(f)
  while f!=0 and f.degrees()[2]>=3:
   k=f.degrees()[2]
   a=C.from_dict({(i,j,0,l):v for (i,j,y,l),v in f.to_dict().items()if y==k})
   f=yf(f-a*Y**(k-3)*Y0)
  return re(f)
 assert all(qrem(f)==0 for f in (D,E))
 assert all(qrem(f.compose(al,C.constant(0),Y,A))==0 for f in (K,R,M))
 assert univ(mapq(q2f),2).monic()==FP([-818,1])*FP([-881,1])
 for a0 in (818,881):
  am,bm=[univ(f.compose(tvar,yvar,C0.constant(a0)),1)for f in (Df,Ef)]
  yh=univ(mapq(Y0).compose(tvar,yvar,C0.constant(a0)),1)
  assert am.degree()==12 and am.gcd(bm)==yh and yh.degree()==3
  count=0
  for a1,mu in yh.factor()[1]:
   assert mu==1
   F=fq_default_ctx(modulus=a1,var='y');Z=fq_default_poly_ctx(F);y=F.gen()
   def mm(f):
    cc=[F(0)for i in range(f.degrees()[0]+1)]
    for (i,j,k),v in f.to_dict().items():cc[i]+=F(int(v)*pow(a0,k,P0)%P0)*y**j
    return Z(cc)
   k0,r0,m0=map(mm,(Kf,Rf,Mf))
   assert k0.degree()==4 and k0.gcd(r0).gcd(m0)==Z.gen()
   count+=a1.degree()
  assert count==3
 print('host residue',eta0,': six quadratic-scale y residues force the exact t=0 witness',flush=True)

 def local(F,Z,aa,f,j,y=None):
  v=[F(0)for i in range(f.degrees()[j]+1)]
  for a,c in f.to_dict().items():
   i,k,l=a
   z=F(int(c))*aa**l
   if y is not None:z*=y**k
   v[a[j]]+=z
  return Z(v)
 def ev(F,a0,y0,f):
  return sum((F(fp(fmpq(str(v))))*a0**i*y0**j for (i,j),v in sp.Poly(f,sym_a,sym_y).terms()),F(0))
 count=0
 for ff,mu in jqa.factor()[1]:
  assert mu==1
  F=fq_default_ctx(modulus=ff,var='a');Z=fq_default_poly_ctx(F);a0=F.gen()
  p0,p1,qf=[local(F,Z,a0,f,1)for f in (Df,Ef,Qg)]
  qy=p0.gcd(qf)
  assert p0.degree()==12 and qf.degree()==1 and qy.degree()==1 and p0.gcd(p1)==qy
  y0=-qy[0]/qy[1]
  assert ev(F,a0,y0,PB)!=0 and -ev(F,a0,y0,PC)/ev(F,a0,y0,PB)==y0
  assert y0 not in (0,1,2,a0) and a0 not in (0,2,4)
  assert local(F,Z,a0,Kf,0,y0).degree()==4
  Ar=(a0-3)*(a0-4)*y0*y0+(a0*a0+4*a0-20)*y0-8*(a0*a0-3*a0+1)
  b0=(a0*a0-10*a0+20)*y0+4*a0*a0-10*a0
  assert all(v!=0 for v in (Ar,b0,(a0-3)*y0-4*a0+10,(a0-2)*y0-a0))
  count+=ff.degree()
 assert count==14
 print('host residue',eta0,': all 14 virtual clean witnesses violate the exact nonzero raw amplitude',flush=True)
 cnt=Counter()
 for ff,mu in jo.factor()[1]:
  assert mu==1
  F=fq_default_ctx(modulus=ff,var='a');Z=fq_default_poly_ctx(F);a0=F.gen()
  p0,p1=[local(F,Z,a0,f,1)for f in (Df,Ef)]
  yq=p0.gcd(p1)
  assert p0.degree()==12 and yq.degree()==1
  y0=-yq[0]/yq[1]
  kt,rt,mt=[local(F,Z,a0,f,0,y0)for f in (Kf,Rf,Mf)]
  assert kt.degree()==4
  tg=kt.gcd(rt).gcd(mt)
  if tg.degree()==0:
   cnt['t']+=ff.degree()
   continue
  assert tg.degree()==1 and ev(F,a0,y0,PB)!=0
  t=-tg[0]/tg[1];b0=-ev(F,a0,y0,PC)/ev(F,a0,y0,PB)
  assert literal_mixed_clean11(P0,eta0,F,Z,t,a0,y0,b0)==('clean11 gcd',0)
  cnt['clean11']+=ff.degree()
 assert cnt=={'t':459,'clean11':120}
 print('host residue',eta0,': 459 original t failures and 120 original clean11 failures',flush=True)

for midpoint in (True,False):exact_replay(midpoint)
