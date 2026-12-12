# Midpoint distinct nonzero raw pair: exact scale projection and original clean11 exclusion.
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
_pinned=Path(__file__).resolve().parent.parent / "erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-clean-ten-slope-recovery" / "replay.py"
with redirect_stdout(StringIO()):
 _bd=run_path(str(_pinned))
globals().update({n:v for n,v in _bd.items()if not n.startswith('__')})

from flint import fmpq_mpoly_ctx,fmpz_mpoly_ctx,fmpz_poly
from time import monotonic
from math import lcm,gcd
C1=fmpq_mpoly_ctx.get(('t','y','S'))
tt,yy,ss=C1.gens();nil=C1.constant(0)
eta=fmpq(1,2);q0=[-1,20,-120,300,-330,132]
h=[sum(q0[i]*eta**(i-1-j)for i in range(j+1,6))for j in range(5)]
P=lambda z:sum((a*z**i for i,a in enumerate(h)),nil)
T=lambda z:3*z*z-15*z+20
B=lambda z:-3*ss*ss+2*ss*z+11*ss-5*z-10
z0=yy*(yy-2)*(2*yy-5)-ss*T(yy)
def dv(a,b):q,e=divmod(a,b);assert e==0;return q
K=dv(8*P(tt*ss)-ss*ss*T(ss)*P(2*tt),ss-2)
R=dv(dv(8*ss*B(yy)*P(tt*yy)-yy*yy*T(ss)*z0*P(2*tt),yy-2)-ss*B(ss)*K,yy-ss)
qP=lambda f:C1.from_dict({(0,a[3],a[2]):b for a,b in f.to_dict().items()})
a,b,c,*A=map(qP,marker_coefficients)
M=a*(tt-eta)*P(tt)+(b*tt+c*eta)*P(2*tt)+sum((h[j]*tt**j*(tt*A[j]+eta*A[j+5])for j in range(5)),nil)
cp=lambda p,j:C1.from_dict({(0,e[1],e[2]):a for e,a in p.to_dict().items()if e[0]==j})
mk=cp(K,4)

# S=4 lowers the true t leader, so check the unstripped actual equations.
s4=C1.constant(4)
K4,R4,M4=[f.compose(tt,yy,s4)for f in (K,R,M)]
assert [f.degrees()for f in (K4,R4,M4)]==[(3,0,0),(4,3,0),(4,18,0)]
assert K4.resultant(R4,'t').gcd(K4.resultant(M4,'t')).degrees()==(0,0,0)
print('midpoint S=4: true cubic inlet and no common clean-tenth clock',flush=True)
Mr=M
while Mr.degrees()[0]>=4:
 n=Mr.degrees()[0];Mr=mk*Mr-cp(Mr,n)*tt**(n-4)*K
pp=cp(Mr,0)
for n in range(1,Mr.degrees()[0]+1):pp=pp.gcd(cp(Mr,n))
z0,_,_,_=C.gens()
def SG(f):
 m=f.degrees()[0]
 return qP(sum((co(f,0,j)*(-jp0)**j*jp1**(m-j)for j in range(m+1)),C.constant(0)))
guards=[ss*(ss-1)*(ss-2)*(ss-4)*T(ss)*yy*(yy-2)*(yy-ss)*B(yy)]
for f in (Pmap.n,Pmap.d,mapk(sym(F1)).n,mapk(sym(Hx)).n,(1-Rmap+Pmap).n,(4-2*Rmap+Pmap).n,(Rat(S0*S0)-Rat(S0)*Rmap+Pmap).n,jp1):
 guards.append(SG(f))
for f,m in pp.factor()[1]:assert any(f.gcd(a).degrees()==f.degrees()for a in guards)
Mc=dv(Mr,pp)
assert Mc.degrees()==(3,3,9)
D=K.resultant(R,'t')
E=dv(K.resultant(Mc,'t'),(ss-4)**3*ss**6)
assert D.degrees()==(0,12,20) and E.degrees()==(0,12,36)
J=D.resultant(E,'y')
assert J.degrees()==(0,0,656)
G=(ss-1)**3*(3*ss*ss-6*ss-4)**3*(ss-4)**7*(ss-3)**16*(ss-2)**16*(3*ss-5)**16*(9*ss*ss-46*ss+60)**16*ss**80
assert G.degrees()==(0,0,176)
residue0=dv(J,G)
factors=residue0.factor()[1]
assert sorted((a.degrees()[2],m)for a,m in factors)==[(108,1),(372,1)]
Fj={a.degrees()[2]:a for a,m in factors}
print('midpoint scale norm degree 656: exact artifact divisor 176 and irreducible fields 108 and 372',flush=True)
for Sval,Ypol in ((3,(yy-4)**4),(fmpq(5,3),yy**4)):
 s0=C1.constant(Sval)
 a,b=[x.compose(tt,yy,s0)for x in (D,E)]
 assert a.gcd(b)==Ypol
assert B(yy).compose(tt,C1.constant(4),C1.constant(3))==0
qa=3*ss*ss-6*ss-4
YY=yy**3-(ss+5)*yy**2/2+(ss-fmpq(2,3))*yy+(ss+4)/3
Yu=YY
def ydmod(a,b):
 a=a%qa;b=b%qa
 while a!=0 and a.degrees()[1]>=b.degrees()[1]:
  j=a.degrees()[1];k=b.degrees()[1]
  c=C1.from_dict({(i,0,k0):v for (i,j0,k0),v in a.to_dict().items()if j0==j})
  a=(a-c*yy**(j-k)*b)%qa
 return a
assert all(ydmod(x,Yu)==0 for x in (D,E))
# The remaining gcd degree at this quadratic is checked at the chosen good place.
o=C1.constant(0)
assert K.compose(o,yy,ss)%qa==0
assert all(ydmod(f.compose(o,yy,ss),Yu)==0 for f in (R,M))
print('exact artifact witnesses: S=3 forces B*=0, S=5/3 forces y=0, and the quadratic admits t=0',flush=True)

# Use true paid columns; the raw pair is kept in the monic quadratic algebra.
def literal_clean_next(p,eta,F,Z,t,S,y,R,P):
 from itertools import permutations
 from math import prod
 iv=lambda x:pow(x%p,-1,p)
 q0,q1=F(0),F(1);one=(q1,q0);xx=(q0,q1);Y=Z.gen()
 def add(a,b):return a[0]+b[0],a[1]+b[1]
 def sub(a,b):return a[0]-b[0],a[1]-b[1]
 def sm(c,a):return c*a[0],c*a[1]
 def mul(a,b):
  d=a[1]*b[1]
  return a[0]*b[0]-P*d,a[0]*b[1]+a[1]*b[0]+R*d
 def dp(a,b):return sum((a*b for a,b in zip(a,b)),q0)
 def dpp(a,b):
  o=(q0,q0)
  for ka,va in zip(a,b):o=add(o,sm(ka,va))
  return o
 def lift(a):return a*q1,q0
 def matdet(m):
  return sum(((-1)**sum(a>b for i,a in enumerate(v)for b in v[i+1:])*prod(m[i][j]for i,j in enumerate(v))for v in permutations(range(len(m)))),Z([]))
 def lc(a,i):return a[i] if i<=a.degree()else q0
 Q5=[-1,20,-120,300,-330,132]
 Pc=[F(sum(Q5[i]*pow(eta,i-1-j,p)for i in range(j+1,6)))for j in range(5)]
 Pa=lambda x:sum((u*x**j for j,u in enumerate(Pc)),q0)
 F0=lambda x:x*sum((F(u)*x**i for i,u in enumerate(Q5)),q0)
 if t==0 or Pa(2*t)==0:return ('scale guards',)
 if S in (0,1,2) or y in (0,2,S):return ('old labels',)
 Q=x2=mul(xx,xx);x3=mul(x2,xx);x4=mul(x3,xx);x5=mul(x4,xx)
 Tc=3*S*S-15*S+20
 Sdot=3*S**3-15*S*S+24*S-4;n=2*S*(3*S*S-13*S+18)
 f1=(S*S-S-6)*P*P+(-3*S*S+8*S+8)*P*R+(2*S*S-8*S)*(R*R-2*P)+(4*S*S-20*S-12)*P+12*S*R-4*S*S
 h=(3*S**4-12*S**3+5*S*S+32*S-12)*P*P+(-9*S**4+39*S**3-42*S*S-36*S+8)*P*R+(6*S**4-30*S**3+48*S*S-8*S)*(R*R-2*P)+(24*S**4-96*S**3+104*S*S+64*S)*P+(-12*S**4+52*S**3-72*S*S)*R
 if any(a==0 for a in (Tc,Sdot,P,f1,h,R*R-4*P,(1-R+P),(4-2*R+P),(S*S-S*R+P))):return ('raw guards',)
 V=sm(-f1/((S-2)*h),sub(sm(Sdot,x3),sm(n,x2)))
 if V[0]*V[0]+R*V[0]*V[1]+P*V[1]*V[1]==0:return ('no raw V',)
 g=lambda a,b:[iv(2)*(a*a-b),iv(3)*(a**3-b),iv(4)*(a**4+(a-2)*b),(1-a)*b,iv(5)*(a**5+(a*a+a-3)*b)]
 B=lambda a,b:[a,a*a,a**3,b,a**4+iv(5)*(a-1)*b]
 x0=[F(1),F(2),F(2),S,S]
 v0=[q1,F(-4),q0,S*S*(2-S),q0]
 w0=[q0,q0,F(-4)*iv(3),S*S*(S-1)*(3*S-7)*iv(3),-S**3*Tc*iv(12)]
 broad=list(zip(*(B(a,b)for a,b in zip(x0,v0))))
 mat=[list(a)+[F(int(i==j))for j in range(5)]for i,a in enumerate(broad)]
 for j in range(5):
  k=next(i for i in range(j,5)if mat[i][j]!=0)
  mat[j],mat[k]=mat[k],mat[j];d=mat[j][j];mat[j]=[a/d for a in mat[j]]
  for i in range(5):
   if i!=j:
    u=mat[i][j];mat[i]=[a-u*b for a,b in zip(mat[i],mat[j])]
 inv=[a[5:]for a in mat]
 fit=lambda a:[dp(a,b)for b in zip(*inv)]
 UU=fit([(a-1)*b for a,b in zip(x0,v0)])
 W0=lambda x:dp(UU,g(x,q0))
 VV=mul(sub(xx,one),V)
 bpair=[xx,x2,x3,V,add(x4,sm(iv(5),VV))]
 gr=[sm(iv(2),sub(x2,V)),sm(iv(3),sub(x3,V)),sm(iv(4),add(x4,mul(sub(xx,lift(2)),V))),sm(-1,VV),sm(iv(5),add(x5,mul(sub(add(x2,xx),lift(3)),V)))]
 Wr=dpp(UU,gr);U=sub(VV,dpp(UU,bpair))
 assert U==sm(-5,mul(mul(xx,sub(xx,one)),mul(sub(xx,lift(2)),sub(xx,lift(S)))))
 nr=sm(-F(3)*iv(2),lift(t*t*Pa(2*t)))[0];th=F(eta)/t
 Xphys=[q1,F(2),S]
 p1,p2,ps=[(F0(t*a)-nr*(a-th)*w)/v for a,w,v in zip(Xphys,[w0[0],w0[1],w0[3]],[v0[0],v0[1],v0[3]])]
 vpol=add(add(sm(p1/(S-1),mul(sub(xx,lift(2)),sub(xx,lift(S)))),sm(p2/(2-S),mul(sub(xx,one),sub(xx,lift(S))))),sm(ps/((S-1)*(S-2)),mul(sub(xx,one),sub(xx,lift(2)))))
 fx=(q0,q0);ax=one
 for a in [0]+Q5:
  fx=add(fx,sm(a,ax));ax=sm(t,mul(ax,xx))
 ar=sub(sub(fx,sm(nr,mul(sub(xx,lift(th)),Wr))),mul(V,vpol))
 vc=mul(V,mul(sub(xx,one),mul(sub(xx,lift(2)),sub(xx,lift(S)))))
 if ar[0]*vc[1]-ar[1]*vc[0]!=0:return ('raw marker failure',)
 W=lambda b:-F(2)*iv(3)*b*Pa(t*b)/Pa(2*t)
 clw=W(y)
 Uc=-dp(UU,B(y,q0))
 Fr=[fit(a)for a in [[x**5 for x in x0],[a*a*b for a,b in zip(x0,v0)],w0]]
 St=lambda i,a:iv(6)*a**6 if i==0 else q0
 L=[]
 for i,b in enumerate(Fr):
  l2=(dp(b,g(F(2),q0))-St(i,F(2)))/w0[2]
  ls=(dp(b,g(S,q0))-St(i,S))/w0[4]
  L.append(((S-Y)*l2+(Y-2)*ls)/(S-2))
 c0=[x5,mul(x2,V),Wr];cc0=[y**5,q0,clw]
 M=[]
 for i,(b,l) in enumerate(zip(Fr,L)):
  p0=sub(c0[i],dpp(b,bpair))
  r0=dp(b,g(Y,q0))-St(i,Y)-l*W0(Y)
  M.append([p0[0]-l*U[0],p0[1]-l*U[1],cc0[i]-dp(b,B(y,q0))-l*Uc,r0])
 M.append([nr*(Y-th)*U[0],nr*(Y-th)*U[1],nr*(Y-th)*Uc,nr*(Y-th)*W0(Y)-F0(t*Y)])
 from itertools import combinations
 C10=[[Z([a])if isinstance(a,type(q0))else a for a in row]for row in M]
 # Use the exact scalar value even when the clean label coincides with the host in residue.
 for rows in combinations(range(4),3):
  v=matdet([[C10[i][j]for j in (0,1,3)]for i in rows])
  if v(y)!=0:return ('clean10 original failure',)
 e4=(Y-1)*(Y-1+2*t)*(Y-1+S*t)*(Y-1+y*t)
 pr=F(1-eta);fc=F0(1-Y);assert fc%(Y-pr)==0;F0q=fc//(Y-pr)
 Lq=sum((fc[i]*sum((Y**(i-j-1)*iv(j+1)for j in range(i)),Z([]))for i in range(1,7)),Z([]))-(fc-1)//Y*iv(42)
 a=Y*Y*(Y-pr)*Lq*e4%F0q;b=Y*a%F0q;c=Y*b%F0q
 D0=lc(a,3)*lc(b,4)-lc(a,4)*lc(b,3)
 if D0==0:return ('Cauchy degenerate',)
 A=(lc(a,3)*lc(c,4)-lc(a,4)*lc(c,3))/D0
 B0=(lc(b,3)*lc(c,4)-lc(b,4)*lc(c,3))/D0
 H=((1-t*Y)**2-A*(1-t*Y)+B0)/(t*t)
 det=matdet(C10)
 g0=H.gcd(det)
 return ('clean11 gcd',g0.degree())

from flint import fmpz_mod_poly_ctx,fq_default_poly_ctx,fq_default_ctx
p=1697;Fp=fmpz_mod_poly_ctx(p)
fp=lambda c:int(c.numerator)*pow(int(c.denominator),-1,p)%p
def size(f,j):return f.degrees()[j]
def Fscale(f):return Fp([fp(f.to_dict().get((0,0,i),0))for i in range(size(f,2)+1)])
def local(F,Z,S,f,j,y=None):
 v=[F(0)for _ in range(size(f,j)+1)]
 for a,c in f.to_dict().items():
  i,k,l=a
  assert i==0 or j==0
  x=F(fp(c))*S**l
  if y is not None:x*=y**k
  elif j==0:assert k==0
  v[a[j]]+=x
 return Z(v)
def fieldS(c):
 v=Fp(c)
 assert v.is_irreducible()
 F=fq_default_ctx(modulus=v,var='s');Z=fq_default_poly_ctx(F)
 return v,F,Z,F.gen()
q2=Fscale(qa)
assert q2.degree()==2 and q2(818)==0 and q2.derivative()(818)!=0
_,F,Z,S=fieldS([-818,1])
dp,ep=[local(F,Z,S,f,1)for f in (D,E)]
yp=local(F,Z,S,Yu,1)
assert max(dp.degree(),ep.degree())==12 and dp.gcd(ep)==yp.monic() and yp.degree()==3
yp0=Fp([int(c.to_list()[0])for c in yp.coeffs()])
count=0
for y0,mu in yp0.factor()[1]:
 assert mu==1
 YF=fq_default_ctx(modulus=y0,var='y');YZ=fq_default_poly_ctx(YF)
 Y=YF.gen()
 kt,rt,mt=[local(YF,YZ,YF(818),f,0,Y)for f in (K,R,M)]
 assert kt.degree()==4 and kt.gcd(rt).gcd(mt)==YZ.gen()
 count+=y0.degree()
assert count==3
print('quadratic artifact: all three y residues force the original exact t=0 witness',flush=True)

for n,mode in ((108,[1474,337,1088,224,1]),(372,[1005,1138,1288,1])):
 k,F,Z,S=fieldS(mode);fr=Fscale(Fj[n])
 assert fr.degree()==n and fr%k==0 and (fr//k).gcd(k).degree()==0
 dp,ep=[local(F,Z,S,f,1)for f in (D,E)]
 yq=dp.gcd(ep)
 assert max(dp.degree(),ep.degree())==12 and yq.degree()==1
 y=-yq[0]/yq[1]
 kt,rt,mt=[local(F,Z,S,f,0,y)for f in (K,R,M)]
 assert kt.degree()==4
 tg=kt.gcd(rt).gcd(mt)
 if n==372:
  assert tg.degree()==0
  print('degree-372 scale field: the true three t equations have constant gcd',flush=True)
 else:
  assert tg.degree()==1
  t=-tg[0]/tg[1]
  def evalsrc(f,sigma=F(0)):
   return sum((F(fp(c))*sigma**a[0]*S**a[2]*y**a[3]for a,c in f.to_dict().items()),F(0))
  assert evalsrc(jp1)!=0
  st=-evalsrc(jp0)/evalsrc(jp1)
  assert evalsrc(Rmap.d,st)!=0 and evalsrc(Pmap.d,st)!=0
  Rr=evalsrc(Rmap.n,st)/evalsrc(Rmap.d,st);Pr=evalsrc(Pmap.n,st)/evalsrc(Pmap.d,st)
  assert literal_clean_next(p,849,F,Z,t,S,y,Rr,Pr)==('clean11 gcd',0)
  print('degree-108 scale field: the actual clean11 determinant and clock quadratic are coprime',flush=True)
