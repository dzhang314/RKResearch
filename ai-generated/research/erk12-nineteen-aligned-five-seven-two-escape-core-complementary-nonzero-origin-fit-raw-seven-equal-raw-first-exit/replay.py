
from flint import fmpq_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('t','a','x'));t,a,x=C.gens();o=C.constant(0);one=C.constant(1)
def D(y):return sum((b*y**i for i,b in enumerate([-1,20,-120,300,-330,132])),o)
def dv(f,g):
 q,r=divmod(f,g);assert r==0;return q
def shp(f):
 return [(str(g) if sum(g.degrees())<=13 else (g.degrees(),len(g.to_dict())),m)for g,m in f.factor()[1]]
def cf(f,j,i):
 return C.from_dict({tuple(0 if k==j else n for k,n in enumerate(a)):c for a,c in f.to_dict().items()if a[j]==i})
D2=D(2*t);Fa=D(t*a);A2=a*a-6*a+10;T=3*a*a-15*a+20;k=-3*D2/4
vD=32*(a-1)*Fa-a**4*A2*D2
vN=-a*a*A2*(16*Fa-a**3*T*D2)
qD=(5*a-6)*vN+(a*a*(a-2)**2-4*a*(a-1))*vD
qN=-4*a*(a-1)*(a-2)**2*vD
hN=-4*a*(a-1)*(a*a*vD-2*vN)
eN=2*qD+(hN-qN)/2
L=lambda x:D(t)*(2-x)-D2*(x-1)/4
f=x*x*(2-x);WH=x*x*(x-1)*(3*x-7)/3
J=dv(D(t*x)-k*WH-f*L(x),(x-1)*(x-2))
j0,j1,j2,j3=[cf(J,2,i)for i in range(4)]
lD=vN*(a-1)*(a-2)
lN=vD*(Fa-D2*a**3*T/16)-vN*(L(a)+k*(14-3*a*a-3*a)/12)
A0=lD*(j0*qD*qD-j2*hN*qD-j3*eN*hN)-lN*hN*(eN-2*qD)
A1=lD*(j1*qD*qD+j2*eN*qD+j3*(eN*eN-hN*qD))-lN*(2*eN*qD-eN*eN+hN*qD)
guard=t*a*(a-1)*(a-2)*A2*D2*vD*vN*qD
B=[]
for v in (A0,A1):
 assert v!=0
 g=v.gcd(guard**6)
 p=dv(v,g)
 B.append(p)

G=B[0].resultant(B[1],'a')
Z=G
for w in (t,D2,40*t*t-12*t+1):
 while (q:=Z.gcd(w)).degrees()!=(0,0,0):Z=dv(Z,q)
Z=dv(Z,Z.gcd(Z.derivative('t')))

assert G.degrees()==(478,0,0) and Z.degrees()==(171,0,0)
parts=Z.factor()[1]
assert sorted(q.degrees()[0]for q,m in parts)==[4,5,5,5,8,15,34,40,55]
assert all(m==1 for _,m in parts)

C1=fmpq_mpoly_ctx.get(('X','V'))
xx,vv=C1.gens()
ff=xx*xx*(2-xx)
base_plus=-6*xx*xx+2*xx**3+fmpq(7,2)*vv+fmpq(5,2)*(xx**4+(xx-1)*vv/5)
assert base_plus.compose(xx,ff)==2*xx**4
assert base_plus.compose(C1.constant(2),C1.constant(-4))==16
assert base_plus.compose(C1.constant(0),vv)==3*vv
driver_rebate= fmpq(5,4)*(xx-2)*(vv-ff)
assert -base_plus.compose(C1.constant(0),vv)-2*driver_rebate.compose(C1.constant(0),vv)==2*vv

def pairprod(a,b,c,d0,d1,d2,d3):
 return (a**3*d0*d0+2*a*a*b*d1*d0+a*b*b*d1*d1+b*b*c*d2*d2+2*b*c*c*d2*d3
         +c**3*d3*d3+d1*d2*(a*b*c+b**3)+d1*d3*(a*c*c+b*b*c)
         +d2*d0*(a*a*c+a*b*b)+d3*d0*(3*a*b*c-b**3))

C0=fmpq_mpoly_ctx.get(('A','B','C','x','y','z'))
Aa,Bb,Cc,x0,y0,z0=C0.gens()
assert pairprod(Aa,Bb,Cc,C0.constant(1),x0+y0+z0,x0*y0+x0*z0+y0*z0,x0*y0*z0)==(
       (Aa+Bb*(x0+y0)+Cc*x0*y0)*(Aa+Bb*(x0+z0)+Cc*x0*z0)*(Aa+Bb*(y0+z0)+Cc*y0*z0))

from math import comb
from itertools import combinations
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
prime=1697
assert all(prime%j!=0 for j in range(2,42))
U=fmpz_mod_poly_ctx(prime)
def mr(a):return int(a.numerator)*pow(int(a.denominator),-1,prime)%prime
def uv(q):
 d=q.to_dict()
 return U([mr(d.get((j,0,0),fmpq(0)))for j in range(q.degrees()[0]+1)])
qmod=uv(Z)
assert qmod.degree()==171 and qmod.gcd(qmod.derivative()).degree()==0 and qmod(0)!=0
print('Exact zero-clock donor coefficient, raw-first outer degree 478 and guarded squarefree degree 171.',flush=True)

def det(A,z):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*h*det([r[:i]+r[i+1:]for r in A[1:]],z)for i,h in enumerate(A[0])),z)

counts={}
for exact,_ in parts:
 ne=exact.degrees()[0]
 lab=ne
 if ne==5:
  lab='drop2' if cf(B[0],1,19)%exact==0 else ('drop1' if cf(B[0],1,20)%exact==0 else 'old1')
 if lab==8:
  s0=6600*t**4-3960*t**3+804*t*t-54*t+1
  P8=s0*s0+60*t*t*(6*t-1)**2
  assert P8%exact==0 and s0.compose(C.constant(0),a,x)!=0 and s0.compose(C.constant(fmpq(1,6)),a,x)!=0
  counts[lab]=8
  continue
 if lab in(4,'old1'):
  old=2 if lab==4 else 1
  assert all(F.compose(t,C.constant(old),x)%exact==0 and F.derivative('a').compose(t,C.constant(old),x)%exact==0 for F in B)
 if lab in ('drop1','drop2'):
  pd=(19,20) if lab=='drop1' else (18,19)
  assert all(cf(F,1,i)%exact==0 for F,j in zip(B,pd) for i in range(j+1,F.degrees()[1]+1))
 if lab in(15,34,40):
  virtual=qD if lab in(15,40) else a*a*qD-a*eN+hN
  assert B[0].resultant(virtual,'a')%exact==0
 fp=uv(exact)
 assert fp.degree()==ne
 for f,m in fp.factor()[1]:
  assert m==1
  F=fq_default_ctx(modulus=f,var='s',check_modulus=False)
  Z0=fq_default_poly_ctx(F)
  z,ts=Z0.gen(),F.gen()
  assert ts!=0 and Z0([F(int(c))for c in f.coeffs()])(ts)==0
  tp=[ts**i for i in range(21)]
  def at(P):
   ar=[F(0)for _ in range(P.degrees()[1]+1)]
   for(j,k,l),c in P.to_dict().items():
    ar[k]+=F(mr(c))*tp[j]
   return Z0(ar)
  b0,b1=map(at,B)
  g=b0.gcd(b1)
  counts[lab]=counts.get(lab,0)+f.degree()
  if lab in('drop1','drop2'):
   assert (b0.degree(),b1.degree())==pd and g.degree()==0
   continue
  assert b0.degree()==20 and b1.degree()==21
  if lab in(4,'old1'):
   assert g.monic()==(z-old)**2
   continue
  assert g.degree()==1
  aa=-g[0]/g[1]
  if lab in(15,34,40):
   assert b0.gcd(at(virtual)).monic()==g.monic() and b0.derivative()(aa)!=0
   continue

  assert lab==55 and aa not in(0,1,2)
  qd,hh,ee,q2=[at(w)(aa)for w in(qD,hN,eN,qN)]
  assert qd!=0 and q2!=0
  rnorm=z*z*(2-z)*q2-4*(z-1)*(z*z*qd-ee*z+hh)
  rr0=[rnorm[i]*ts**(3-i)for i in range(4)]
  def prod(*L):
   g=[Z0(1)]
   for q in L:
    H=[Z0(0)]*(len(g)+len(q)-1)
    for i,b in enumerate(g):
     for j,c in enumerate(q):H[i+j]+=b*c
    g=H
   return g
  Lh=prod([Z0(-2*ts),Z0(1)],[Z0(-aa*ts),Z0(1)],[z-1,Z0(1)],[Z0(w)for w in rr0])
  Ms=[[sum((g*(Z0(42)/F(i+j+k+1)-1)for i,g in enumerate(Lh)),Z0(0))
          -(Lh[0]if j+k==0 else Z0(0))for k in range(3)]for j in range(4)]
  r=[sum((F((-1)**j*comb(i,j))*rr0[i]for i in range(j,4)),F(0))for j in range(4)]
  pair=pairprod(3*z*z,-4*z,Z0(6),r[3],-r[2],r[1],-r[0])
  assert pair.degree()==6
  gg=pair
  for rows in combinations(Ms,3):
   gg=gg.gcd(det(rows,Z0(0)))
  assert gg.degree()==0

assert counts=={4:4,'old1':5,'drop1':5,'drop2':5,8:8,15:15,34:34,40:40,55:55}
print('Exact old, degree-drop, real-positive and virtual witness blocks checked; all 55 ordinary scales fail the original pair and moments.',flush=True)
