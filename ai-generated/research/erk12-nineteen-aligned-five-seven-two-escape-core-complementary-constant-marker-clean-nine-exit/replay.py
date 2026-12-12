from flint import fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('S','r','t'));S,r,t=C.gens()
d5=[-1,20,-120,300,-330,132]
D=lambda X:sum((c*X**i for i,c in enumerate(d5)),C.constant(0))
def dv(f,g):
 q,r0=divmod(f,g);assert r0==0
 return q
T=3*S*S-15*S+20
Q=(3*S*S-4*S-8)*r*r+(-9*S**3+29*S*S-28*S+20)*r+18*S**3-66*S*S+60*S
Bstar=(2*S-5)*r-(S-2)*(3*S-5)
H=-3*S*r*r+15*S*r-20*S+2*r**3-9*r*r+10*r
K=dv(8*D(S*t)-S*S*T*D(2*t),S-2)
L=8*S*Bstar*D(r*t)-r*r*T*H*D(2*t)
assert (4*D(3*t)-9*D(2*t)).gcd(D(4*t)-D(2*t))==1

M=dv(K.resultant(L,'t'),(r-2)**5*(S-r)**5)
J=Q.resultant(M,'r')

from flint import fmpq
assert K.degrees()==(4,0,5) and L.degrees()==(3,6,5)
assert M.degrees()==(30,20,0) and J.degrees()==(115,0,0)
for z0,gcd0 in [(fmpq(3),r-4),(fmpq(5,3),r)]:
 q=Q.compose(C.constant(z0),r,t);m=M.compose(C.constant(z0),r,t)
 assert q.gcd(m)==gcd0
Jv=dv(J,(S-3)**5*(S-2)**5*(3*S-5)**5*(9*S*S-46*S+60)**5*S**15)

assert Jv.degrees()==(75,0,0)
print('exact ordinary scale degree 75 after all singular and forbidden factors')


from itertools import combinations
from math import prod
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
def scan(p):
 P=fmpz_mod_poly_ctx(p)
 roots=sorted(int(a) for a,m in P(d5).roots()if m==1)
 assert len(roots)==5 and all(a not in (0,1)for a in roots)
 def fp(x):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
 j=P([sum(fp(v)for (s,k,t),v in Jv.to_dict().items()if s==i)%p for i in range(76)])
 factors=j.factor()[1]
 assert j.degree()==75 and j.gcd(j.derivative()).degree()==0
 assert sorted((q.degree(),m)for q,m in factors)=={1697:[(1,1),(5,1),(6,1),(12,1),(23,1),(28,1)],113:[(1,1),(1,1),(6,1),(10,1),(25,1),(32,1)]}[p]
 stat=0
 for f,m in factors:
  F=fq_default_ctx(p,4*f.degree(),var='b');Z=fq_default_poly_ctx(F);z=Z.gen()
  fs=Z([F(int(v))for v in f.coeffs()]);zz=fs.roots()
  assert len(zz)==f.degree() and all(m==1 for _,m in zz)
  ss=zz[0][0]
  def spoly(poly,x,rr=None):
   v=[F(0)for _ in range(poly.degrees()[x]+1)]
   for (i,j,k),c in poly.to_dict().items():v[(i,j,k)[x]]+=F(fp(c))*ss**i*(F(1)if rr is None else rr**j)
   return Z(v)
  q,g=map(lambda v:spoly(v,1),(Q,M));r0=q.gcd(g)
  assert [q.degree(),g.degree(),r0.degree()]==[2,20,1]
  rr=-r0[0]/r0[1]
  Sb=(2*ss-5)*rr-(ss-2)*(3*ss-5)
  assert ss not in (0,1,2,4) and rr not in (0,1,2,ss) and Sb!=0
  assert (3*ss*ss-15*ss+20)!=0
  k,l=map(lambda poly:spoly(poly,2,rr),(K,L));tc=k.gcd(l)
  assert [k.degree(),l.degree(),tc.degree()]==[5,5,1]
  tt=-tc[0]/tc[1]
  assert tt!=0
  xx=((ss-4)*z*z+6*z-2*ss).roots()
  assert len(xx)==2 and all(m==1 for _,m in xx)
  for ii in (0,1):
   t1=1-tt*xx[ii][0];u=1-tt*xx[1-ii][0]
   assert t1!=0 and u!=0 and t1!=u
   ps=(3*z*z-4*(t1+u)*z+6*t1*u).roots()
   assert len(ps)==2 and all(m==1 for _,m in ps)
   for p2,_ in ps:
    den=(t1-p2)*(p2-2*u)-p2*u
    assert den!=0 and p2 not in (0,t1,u,2*t1,2*u)
    a=-t1*p2*u/den
    gs=[2*tt,ss*tt,rr*tt,1-t1,1-u,1-p2,1-a]
    def Leg(z):return ((924*z-2772)*z+3150)*z**4-1680*z**3+420*z*z-42*z+1
    aaG=[(prod(F(k)-x for x in gs),(1-F(k))*Leg(F(k)))for k in roots]
    T0=[[g,h,F(k)*g]for (g,h),k in zip(aaG,roots)]
    det=lambda M:M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
    assert any(det([T0[i]for i in idx])!=0 for idx in combinations(range(5),3))
    stat+=f.degree()
 assert stat==300
 print('split prime',p,': full r and t fibers; 300 original orientation/root hulls excluded',flush=True)
scan(1697)
