# Double-conic (H=0) raw ninth: exact exclusion through the required clean tenth.
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
pinned=Path(__file__).resolve().parent.parent / "erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-nonzero-raw-nine-conic-zero-tap" / "replay.py"
with redirect_stdout(StringIO()):
    data=run_path(str(pinned))
globals().update({n:v for n,v in data.items()if not n.startswith('__')})
# For both actual raw roots x=r,z, use the already proved zero ninth tap.
xv=r2; Vv=u2
Wv=rat3(Wa(r,u))
rg=lambda b:sub2(xv,e2(b))
mult=lambda *a:prod2(a)
def prod2(xs):
 v=one2
 for a in xs:v=mul2(v,a)
 return v
Mguard=prod2((Vv,rg(s1),rg(s2),rg(S)))
det2=lambda a,b:a[0]*b[1]-a[1]*b[0]
L1=mul2(mul2(rg(s2),rg(S)),e2(s1/(S-1)))
L2=mul2(mul2(rg(s1),rg(S)),e2(s1/(2-S)))
LS=mul2(mul2(rg(s1),rg(s2)),e2(s1/((S-1)*(S-2))))
c1=-det2(mul2(Vv,L1),Mguard)
coef2=det2(mul2(Vv,L2),Mguard);coefS=det2(mul2(Vv,LS),Mguard)
kas=(S**3*T/8+fmpq(3,2)*W[3])/V[3]
c2t=fmpq(3,2)*det2(mul2(xv,Wv),Mguard)+coef2-S*kas*coefS
c2e=-fmpq(3,2)*det2(Wv,Mguard)-coef2/2+kas*coefS
c3t=[det2(pow2(xv,j+2),Mguard)for j in range(5)]
c3e=[-det2(pow2(xv,j+1),Mguard)for j in range(5)]
pcs=[c1,c2t,c2e,*c3t,*c3e]
ell=C.constant(1)
for v in pcs:ell=(ell//ell.gcd(v.d))*v.d
lsp=[v.n*(ell//v.d)for v in pcs]
z0g=lsp[0]
for v in lsp[1:]:z0g=z0g.gcd(v)
mod1=[v//z0g for v in lsp]

J3=3*S0**3-11*S0*S0+4*S0+20
E3a=3*S0**3-11*S0*S0+8*S0+8;E3b=3*S0**3-7*S0*S0+12
assert guarded(ell) and guarded(E3a*E3b)
assert norm(u2).n%J3==0 and norm(u2).d.gcd(J3).degrees()==(0,0,0,0)
def cg(a,b):
 while True:
  p=a.gcd(b)
  if p.degrees()==(0,0,0,0):return a.degrees()==(0,0,0,0)
  a=a//p
assert cg(z0g,const_forbidden*J3*(3*S0*S0-11*S0+12))
assert [m.degrees()[2]for m in mod1]==[16,16,15,16,16,16,16,15,16,16,16,16,16]
def export(c):
 return [str(c.to_dict().get((0,0,j,0),0))for j in range(c.degrees()[2]+1)]
coeff_data=[export(x)for x in mod1]
quad_data=[export(x)for x in (B2,B1,B0)]
val_data=[[export(x.n),export(x.d)]for x in u2]
print('double-conic raw marker: the only extra common real factor forces zero raw amplitude exactly',flush=True)
from flint import fmpz_mpoly_ctx,fmpq_mpoly_ctx,fmpq
from math import lcm,gcd,isqrt
C=fmpz_mpoly_ctx.get(('alpha','t','S'))
a,t,S=C.gens()
D5=[-1,20,-120,300,-330,132];A4=a**4-990*a*a+179685
assert all(isqrt(v)**2!=v for v in (990**2-4*179685,179685))
def prim(f):
 c=gcd(*(int(x)for x in f.to_dict().values()))
 return f//c
d=lcm(*(int(fmpq(x).denominator)for row in coeff_data for x in row))
cs=[sum(int(fmpq(x)*d)*S**i for i,x in enumerate(row))for row in coeff_data]
AT=[]
Rguard=S**10*(S-1)**9*(S-2)**12*(3*S**3-11*S*S+8*S+8)**4*(3*S**3-7*S*S+12)**4*(S-4)
assert Rguard.degrees()[2]==56
for E in (a,A4):
 red=lambda z:z%E
 e=red(a+33)
 assert red(sum(c*e**j*66**(5-j)for j,c in enumerate(D5)))==0
 pa=[red(e**i)*66**(4-i)for i in range(5)]
 def pcoeff():
  return [sum(D5[i]*pa[i-1-j] for i in range(j+1,6))for j in range(5)]
 hp=pcoeff()
 P=lambda x:sum(c*x**j for j,c in enumerate(hp))
 T=3*S*S-15*S+20
 K=prim(red((8*P(t*S)-S*S*T*P(2*t))//(S-2)))
 tC=cs[3:8];eC=cs[8:13]
 M=cs[0]*(66*t-e)*P(t)+(cs[1]*66*t+cs[2]*e)*P(2*t)+sum(hp[j]*t**j*(66*t*tC[j]+e*eC[j])for j in range(5))
 M=prim(red(M))
 J=prim(red(K.resultant(M,'t')))
 assert K.degrees()[1]==4 and M.degrees()[1]==5 and J.degrees()[2]==75
 assert K.compose(a,t,C.constant(4)).degrees()[1]==3 and M.compose(a,t,C.constant(4)).degrees()[1]==4
 CQ=fmpq_mpoly_ctx.get(('alpha','t','S'))
 cv=lambda a:CQ.from_dict({ij:int(v)for ij,v in a.to_dict().items()})
 Q,rem=divmod(cv(J),cv(Rguard));assert rem==0 and Q.degrees()[2]==19
 AT.append((K,M,J,Q))
print('both exact projections degree 75 with the same guarded degree-56 divisor',flush=True)
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from collections import Counter
from itertools import combinations,permutations
from math import prod
def probe(p,eta):
 Fp=fmpz_mod_poly_ctx(p)
 ia=(66*eta-33)%p
 idx=0 if (2*eta)%p==1 else 1
 if idx:assert (ia**4-990*ia*ia+179685)%p==0 and (4*ia**3-1980*ia)%p!=0
 Kj,Mj,J0,Q0=AT[idx]
 def image(f):
  out=[0]*(f.degrees()[2]+1)
  for (i,j,k),x in f.to_dict().items():
   assert j==0
   v=(int(x.numerator)%p)*pow(int(x.denominator),-1,p)
   out[k]=(out[k]+v*pow(ia,i,p))%p
  return Fp(out)
 J=image(J0)
 XS=Fp.gen()
 T=3*XS*XS-15*XS+20
 A1=3*XS**3-11*XS*XS+8*XS+8
 A2=3*XS**3-7*XS*XS+12
 Rguard=XS**10*(XS-1)**9*(XS-2)**12*A1**4*A2**4*(XS-4)
 assert J%Rguard==0
 ordinary=J//Rguard
 assert J.degree()==75 and ordinary.degree()==19 and ordinary.monic()==image(Q0).monic()
 assert ordinary.gcd(Rguard).degree()==0 and ordinary.gcd(ordinary.derivative()).degree()==0
 CM=fmpz_mod_mpoly_ctx.get(('t','S'),modulus=p)
 Tm,Sm=CM.gens()
 def cmx(f):
  dd={}
  for (i,j,k),x in f.to_dict().items():dd[(j,k)]=(dd.get((j,k),0)+int(x)*pow(ia,i,p))%p
  return CM.from_dict(dd)
 def mok(g):
  c=[int(g.to_dict().get((0,j),0))for j in range(g.degrees()[1]+1)]
  return Fp(c)
 KK,MM=cmx(Kj),cmx(Mj)
 assert mok(KK.resultant(MM,'t')).monic()==J.monic()
 P4=lambda f:Fp([int(f.compose(Tm,CM.constant(4)).to_dict().get((i,0),0))for i in range(f.degrees()[0]+1)])
 ka,ma=P4(KK),P4(MM)
 assert ka.degree()==3 and ma.degree()==4 and ka.gcd(ma).degree()==0
 covered=0
 for f,m in ordinary.factor()[1]:
  assert m==1
  dd=f.degree()
  F=fq_default_ctx(modulus=f,var='s');Z=fq_default_poly_ctx(F)
  S=F.gen()
  vals=lambda row:sum((F((int(fmpq(x).numerator)%p)*pow(int(fmpq(x).denominator),-1,p))*S**i for i,x in enumerate(row)),F(0))
  assert S not in (0,1,2)
  A,B,C0=map(vals,quad_data)
  assert A!=0 and (B*B-4*A*C0)!=0 and C0*(A+B+C0)*(4*A+2*B+C0)*(A*S*S+B*S+C0)!=0
  assert all(vals(b)!=0 for a,b in val_data)
  U=[vals(a)/vals(b)for a,b in val_data]
  pf=lambda poly:Z([sum((F(int(c))*S**j for (r,j),c in poly.to_dict().items()if r==i),F(0))for i in range(poly.degrees()[0]+1)])
  k,m=pf(KK),pf(MM)
  g=k.gcd(m)
  assert k.degree()==4 and m.degree()==5 and g.degree()==1
  tb=-g[0]/g[1]
  assert try_clean(p,eta,F,Z,S,tb,-B/A,C0/A,U)==('clean10',4,0)
  covered+=dd
 assert covered==19
 print('all 19 ordinary scales fail the true aggregate-column clean tenth at host residue',eta,flush=True)

def try_clean(p,eta,F,Z,S,t,R,P,U):
 inv=lambda v:pow(v%p,-1,p)
 z=Z.gen();q0=F(0);q1=F(1);one=(q1,q0);xx=(q0,q1)
 def add(a,b):return a[0]+b[0],a[1]+b[1]
 def sub(a,b):return a[0]-b[0],a[1]-b[1]
 def scl(c,a):return c*a[0],c*a[1]
 def mul(a,b):
  d=a[1]*b[1]
  return a[0]*b[0]-P*d,a[0]*b[1]+a[1]*b[0]+R*d
 def dp(a,b):return sum((x*y for x,y in zip(a,b)),q0)
 def dpp(a,b):
  v=(q0,q0)
  for i,j in zip(a,b):v=add(v,scl(i,j))
  return v
 def pw(a,n):
  v=one
  for j in range(n):v=mul(v,a)
  return v
 Pp=[F(132),F(132*eta-330),F(132*eta**2-330*eta+300),F(132*eta**3-330*eta**2+300*eta-120),F(132*eta**4-330*eta**3+300*eta**2-120*eta+20)][::-1]
 Pa=lambda a:sum((v*a**i for i,v in enumerate(Pp)),q0)
 FF=lambda a:a*(132*a**5-330*a**4+300*a**3-120*a*a+20*a-1)
 if t==0 or Pa(2*t)==0:return ('scale guard',t==0)
 bv=U[0]*U[0]+R*U[0]*U[1]+P*U[1]*U[1]
 if bv==0:return ('V norm zero',)
 T=3*S*S-15*S+20
 if T==0:return ('T zero',)
 # Original old frame and true base advance at a prospective clean receiver.
 B=lambda a,v:[a,a*a,a**3,v,a**4+inv(5)*(a-1)*v]
 rh=lambda a,v:[inv(2)*(a*a-v),inv(3)*(a**3-v),inv(4)*(a**4+(a-2)*v),(1-a)*v,inv(5)*(a**5+(a*a+a-3)*v)]
 x0=list(map(F,[1,2,2]))+[S,S];v0=list(map(F,[1,-4,0]))+[S*S*(2-S),q0]
 w0=[q0,q0,F(-4)*inv(3),S*S*(S-1)*(3*S-7)*inv(3),-S**3*T*inv(12)]
 paid=list(zip(*(B(a,b)for a,b in zip(x0,v0))))
 mat=[list(a)+[F(int(i==j))for j in range(5)]for i,a in enumerate(paid)]
 for j in range(5):
  pp=next(i for i in range(j,5)if mat[i][j]!=0)
  mat[j],mat[pp]=mat[pp],mat[j]
  d=mat[j][j];mat[j]=[a/d for a in mat[j]]
  for i in range(5):
   if i!=j:
    d=mat[i][j];mat[i]=[a-d*b for a,b in zip(mat[i],mat[j])]
 MI=[a[5:]for a in mat]
 cf=lambda a:[dp(a,b)for b in zip(*MI)]
 bot=cf([(x-1)*v for x,v in zip(x0,v0)])
 W0=lambda y:dp(bot,rh(y,q0))
 ind=[[a**5 for a in x0],[a*a*b for a,b in zip(x0,v0)],w0]
 bb=[cf(a)for a in ind]
 sc=[inv(6)*z**6,Z([]),Z([])]
 LL=[((S-z)*(dp(f,rh(F(2),q0))-(F(2)**6*inv(6)if i==0 else q0))/w0[2]+(z-2)*(dp(f,rh(S,q0))-(S**6*inv(6)if i==0 else q0))/w0[4])/(S-2)for i,f in enumerate(bb)]
 # Work with the aggregate taps against 1 and X in the true quadratic.
 x2=mul(xx,xx);x3=mul(x2,xx);x4=mul(x3,xx);x5=mul(x4,xx)
 drv=mul(sub(xx,one),U)
 bp=[xx,x2,x3,U,add(x4,scl(inv(5),drv))]
 rn=[scl(inv(2),sub(x2,U)),scl(inv(3),sub(x3,U)),scl(inv(4),add(x4,mul(sub(xx,scl(F(2),one)),U))),scl(-1,drv),scl(inv(5),add(x5,mul(sub(add(x2,xx),scl(F(3),one)),U)))]
 Wpair=dpp(bot,rn);Araw=[x5,mul(x2,U),Wpair]
 Ure=sub(drv,dpp(bot,bp))
 xe,xt,xs=[sub(xx,scl(b,one))for b in (F(1),F(2),S)]
 assert Ure==scl(-5,mul(mul(xx,xe),mul(xt,xs)))
 nu=-F(3)*inv(2)*t*t*Pa(2*t);theta=F(eta)/t
 thx=sub(xx,scl(theta,one))
 fm=(q0,q0)
 for j,c in enumerate([-1,20,-120,300,-330,132]):
  fm=add(fm,scl(c*t**(j+1),pw(xx,j+1)))
 m1=FF(t)
 m2=FF(2*t)/F(-4)
 ms=(FF(t*S)-nu*(S-theta)*w0[3])/v0[3]
 mbase=add(add(scl(m1/(S-1),mul(xt,xs)),scl(m2/(2-S),mul(xe,xs))),scl(ms/((S-1)*(S-2)),mul(xe,xt)))
 rh0=sub(sub(fm,scl(nu,mul(thx,Wpair))),mul(U,mbase))
 ag=mul(U,mul(xe,mul(xt,xs)))
 assert rh0[0]*ag[1]-rh0[1]*ag[0]==0
 res=[]
 for i,f in enumerate(bb):
  co0=sub(Araw[i],dpp(f,bp))
  res.append([co0[0]-LL[i]*Ure[0],co0[1]-LL[i]*Ure[1],dp(f,rh(z,q0))-sc[i]-LL[i]*W0(z)])

 res.append([nu*(z-theta)*Ure[0],nu*(z-theta)*Ure[1],nu*(z-theta)*W0(z)-FF(t*z)])
 def det(rows):
  return sum(((-1)**sum(a>b for i,a in enumerate(jj)for b in jj[i+1:])*prod(rows[i][j]for i,j in enumerate(jj))for jj in permutations(range(3))),Z([]))
 old=z*(z-2)*(z-S)
 mm=[det([res[i]for i in I])for I in combinations(range(4),3)]
 assert all(m%old==0 for m in mm)
 qq=[m//old for m in mm]
 g=qq[0]
 for a in qq[1:]:g=g.gcd(a)
 return ('clean10',max(a.degree()for a in qq),g.degree())
for eta in (849,216):probe(1697,eta)
