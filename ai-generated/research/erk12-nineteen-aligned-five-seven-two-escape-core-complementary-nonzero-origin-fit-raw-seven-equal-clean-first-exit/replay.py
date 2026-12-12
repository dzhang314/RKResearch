
from flint import fmpq_mpoly_ctx, fmpq
C=fmpq_mpoly_ctx.get(('t','a','h','x'));t,a,h,x=C.gens();o=C.constant(0);one=C.constant(1)
def dv(a,b):
 q,r=divmod(a,b);assert r==0;return q
def shp(f):
 return [(str(g)if sum(g.degrees())<=16 else (g.degrees(),len(g.to_dict())),m)for g,m in f.factor()[1]]
def cf(f,j,k):
 return C.from_dict({tuple(0 if i==j else u for i,u in enumerate(a)):b for a,b in f.to_dict().items()if a[j]==k})
D=lambda x:sum((a*x**i for i,a in enumerate([-1,20,-120,300,-330,132])),o)
K=-3*D(2*t)/4
f=x*x*(2-x);WH=x*x*(x-1)*(3*x-7)/3
L=lambda x:D(t)*(2-x)-D(2*t)*(x-1)/4
J=dv(D(t*x)-K*WH-f*L(x),(x-1)*(x-2))
j0,j1,j2,j3=[cf(J,3,i)for i in range(4)]
L2=a*a-6*a+10
M0=2*(a-1);E0=2*a*a+M0*h
Gden=12*(a-1)*(a-2)*L2
Gnum=-(h*(12*L(a)+K*(14-3*a*a-3*a))*L2+20*K*(a-1)*(a-2)*(a*a-h))
A0=Gden*a*a*(j0-j2*h)-Gden*j3*E0*h-Gnum*M0*h
A1=Gden*(a**4*j1+a*a*j2*E0+j3*(E0*E0-a**4*h))-Gnum*(a**4-E0*M0)

A0p=dv(A0,(a-2)*(a-1))
A1p=dv(A1,a-2)
P=A0p.resultant(A1p,'h')
P=dv(P,a**4*(a*a-6*a+10))
B=dv(D(t*a)-D(2*t)*a**3*(3*a*a-15*a+20)/16,a-2)
Z=B.resultant(P,'a')
Q=dv(dv(Z,Z.gcd(Z.derivative('t'))),t)

from math import comb
from itertools import combinations
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
prime=1609
U=fmpz_mod_poly_ctx(prime)
def mr(a):return int(a.numerator)*pow(int(a.denominator),-1,prime)%prime
def univ(q):
 d=q.to_dict()
 return U([mr(d.get((j,0,0,0),fmpq(0)))for j in range(q.degrees()[0]+1)])

assert Z.degrees()==(125,0,0,0) and Q.degrees()==(76,0,0,0)
parts=Q.factor()[1]
assert sorted(f.degrees()[0] for f,m in parts)==[4,5,5,14,23,25]
assert all(m==1 for _,m in parts)
qmod=univ(Q)
assert qmod.degree()==76 and qmod.gcd(qmod.derivative()).degree()==0
print('Clean-first equal pair: exact scale projection degree 125, squarefree guarded degree 76.',flush=True)

def det(A,z):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*h*det([r[:i]+r[i+1:]for r in A[1:]],z)
             for i,h in enumerate(A[0])),z)

def pairprod(a,b,c,d0,d1,d2,d3):
 return (a**3*d0*d0+2*a*a*b*d1*d0+a*b*b*d1*d1+b*b*c*d2*d2+2*b*c*c*d2*d3
         +c**3*d3*d3+d1*d2*(a*b*c+b**3)+d1*d3*(a*c*c+b*b*c)
         +d2*d0*(a*a*c+a*b*b)+d3*d0*(3*a*b*c-b**3))

C0=fmpq_mpoly_ctx.get(('A','B','C','x','y','z'))
A,B0,Cc,x0,y0,z0=C0.gens()
assert pairprod(A,B0,Cc,C0.constant(1),x0+y0+z0,x0*y0+x0*z0+y0*z0,x0*y0*z0)==(
       (A+B0*(x0+y0)+Cc*x0*y0)*(A+B0*(x0+z0)+Cc*x0*z0)*(A+B0*(y0+z0)+Cc*y0*z0))

counts={}
for g,_ in parts:
 n=g.degrees()[0]
 lab= n if n!=5 else ('drop' if cf(B,1,4)%g==0 else 'old1')
 def eval_a(X,i):
  return X.compose(t,C.constant(i),h,x)
 if lab in (4,'old1'):
  old=2 if lab==4 else 1
  assert eval_a(B,old)%g==0 and eval_a(P,old)%g==0
 if lab=='drop':
  assert cf(B,1,4)%g==0
  assert all(cf(P,1,i)%g==0 for i in (14,15))
 if lab in (14,25):
  W=([v.compose(t,a,a*a,x)for v in (A0p,A1p)] if lab==14 else [cf(v,2,2)for v in (A0p,A1p)])
  assert all(B.resultant(w,'a')%g==0 for w in W)
 fp=univ(g)
 assert fp.degree()==n
 for fi,m in fp.factor()[1]:
  assert m==1
  F=fq_default_ctx(modulus=fi,var='s',check_modulus=False)
  Z0=fq_default_poly_ctx(F)
  z,tt=Z0.gen(),F.gen()
  assert tt!=0 and Z0([F(int(b))for b in fi.coeffs()])(tt)==0
  def at(poly,axis,aa=None):
   vc=[F(0) for _ in range(poly.degrees()[axis]+1)]
   ts=[tt**i for i in range(poly.degrees()[0]+1)]
   ac=None if aa is None else [aa**i for i in range(poly.degrees()[1]+1)]
   for dd,c in poly.to_dict().items():
    vc[dd[axis]]+=F(mr(c))*ts[dd[0]]*(F(1)if ac is None else ac[dd[1]])
   return Z0(vc)
  b0,p0=at(B,1),at(P,1)
  ga=b0.gcd(p0)
  counts[lab]=counts.get(lab,0)+fi.degree()
  if lab=='drop':
   assert b0.degree()==3 and p0.degree()==13 and ga.degree()==0
   continue
  assert b0.degree()==4 and ga.degree()==1
  aa=-ga[0]/ga[1]
  if lab in (4,'old1'):
   assert aa==old
   continue
  assert aa not in (0,1,2) and aa*aa-6*aa+10!=0
  if lab in (14,25):
   assert b0.derivative()(aa)!=0
   assert all(b0.gcd(at(w,1)).monic()==ga.monic() for w in W)

  h0,h1=at(A0p,2,aa),at(A1p,2,aa)
  gh=h0.gcd(h1)
  if lab==25:
   assert h0.degree()==h1.degree()==1 and gh.degree()==0
   continue
  assert h0.degree()==2 or h1.degree()==2
  assert gh.degree()==1
  hh=-gh[0]/gh[1]
  if lab==14:
   assert hh==aa*aa
   continue
  assert lab==23 and hh!=0 and hh!=aa*aa
  ee=2+2*(aa-1)*hh/aa**2
  Q2=4-2*ee+hh
  assert Q2!=0
  rnorm=z*z*(2-z)*Q2-4*(z-1)*(z*z-ee*z+hh)
  rr0=[rnorm[i]*tt**(3-i) for i in range(4)]
  def prod(*L):
   g=[Z0(1)]
   for b in L:
    H=[Z0(0)]*(len(g)+len(b)-1)
    for i,u in enumerate(g):
     for j,v in enumerate(b):H[i+j]+=u*v
    g=H
   return g
  G=prod([Z0(-2*tt),Z0(1)],[Z0(-aa*tt),Z0(1)],[z-1,Z0(1)],[Z0(w) for w in rr0])
  Ms=[[sum((g*(Z0(42)/F(i+j+k+1)-1) for i,g in enumerate(G)),Z0(0))
       -(G[0]if j+k==0 else Z0(0)) for k in range(3)] for j in range(4)]
  r=[sum((F((-1)**j*comb(i,j))*rr0[i] for i in range(j,4)),F(0)) for j in range(4)]
  x0,x1,x2=3*z*z,-4*z,Z0(6)
  d0,d1,d2,d3=r[3],-r[2],r[1],-r[0]
  pair=pairprod(x0,x1,x2,d0,d1,d2,d3)
  assert pair.degree()==6
  gp=pair
  for rows in combinations(Ms,3):
   gp=gp.gcd(det(rows,Z0(0)))
  assert gp.degree()==0

assert counts=={4:4,'drop':5,'old1':5,14:14,23:23,25:25}
print('Exact old and virtual witnesses checked: 4+5+5+14+25; all 23 other scales fail the original late pair and moments.',flush=True)
