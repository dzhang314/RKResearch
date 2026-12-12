from flint import fmpq_mpoly_ctx,fmpq
d5=[-1,20,-120,300,-330,132]
def model(mid):
 C=fmpq_mpoly_ctx.get(('alpha','S','r'))
 al,S,r=C.gens()
 EE=al if mid else al**4-990*al*al+179685
 re=lambda f:f%EE
 eta=C.constant(fmpq(1,2))if mid else (al+33)/66
 pc=[re(sum((d5[i]*eta**(i-1-j)for i in range(j+1,6)),C.constant(0)))for j in range(5)]
 rP=lambda z:re(sum((v*(eta*z)**j*r**(4-j)for j,v in enumerate(pc)),C.constant(0)))
 Q=(3*S*S-4*S-8)*r*r+(-9*S**3+29*S*S-28*S+20)*r+18*S**3-66*S*S+60*S
 M0=re(8*rP(S)-S*S*(3*S*S-15*S+20)*rP(C.constant(2)))
 M,R=divmod(M0,S-2);assert re(R)==0
 J=re(M.resultant(Q,'S'))
 assert [f.degrees()[1:]for f in (M,Q,J)]==[(3,4),(3,2),(0,18)]
 assert re(sum((v*eta**i for i,v in enumerate(d5)),C.constant(0)))==0
 print('exact S projection: degree 18, divided by guarded r²',flush=True)

 H,rr=divmod(J,r*r);assert rr==0 and H.degrees()[2]==16
 return C,al,S,r,eta,pc,EE,re,M,Q,H


import sympy as sp
from itertools import combinations
from math import prod
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
p=1697
roots=[216,337,849,1361,1482]
Pd=fmpz_mod_poly_ctx(p)(d5)
assert sorted((int(a),m)for a,m in Pd.roots())==[(r,1)for r in roots]
assert Pd.degree()==5
x=sp.Symbol('x')
assert sp.Poly(x**4-990*x**2+179685,x).is_irreducible
def inspect(mid):
 C,al,S,r,eta,pc,EE,re,M0,Q0,J=model(mid)
 P=fmpz_mod_poly_ctx(p)
 et=849 if mid else 216;aa=0 if mid else (66*et-33)%p
 if not mid:assert (aa**4-990*aa*aa+179685)%p==0 and (4*aa**3-1980*aa)%p!=0
 def fp(x):
  return int(x.numerator)*pow(int(x.denominator),-1,p)%p
 j=P([sum(fp(v)*pow(aa,l,p)for (l,j,k),v in J.to_dict().items()if k==i)%p for i in range(17)])
 factors=j.factor()[1]
 assert j.degree()==16 and j.gcd(j.derivative()).degree()==0
 assert sorted((q.degree(),m)for q,m in factors)==([(2,1),(5,1),(9,1)]if mid else [(1,1),(15,1)])
 stat=0
 for ff,m in factors:
  F=fq_default_ctx(p,4*ff.degree(),var='b');Z=fq_default_poly_ctx(F);z=Z.gen()
  Jr=Z([F(int(v))for v in ff.coeffs()])
  rr0=Jr.roots()
  assert len(rr0)==ff.degree() and all(m==1 for _,m in rr0)
  rr=rr0[0][0]
  def spec(f):
   out=[F(0)for _ in range(f.degrees()[1]+1)]
   for (l,i,k),v in f.to_dict().items():out[i]+=F(fp(v)*pow(aa,l,p)%p)*rr**k
   return Z(out)
  q,k=map(spec,(Q0,M0));sy=q.gcd(k)
  assert [q.degree(),k.degree(),sy.degree()]==[3,3,1]
  s=-sy[0]/sy[1]
  assert rr not in (0,1,2,s) and s not in (0,1,2,4)
  assert s*s*(2-s)!=0 and (3*s*s-15*s+20)!=0
  assert (2*rr*(rr-1)*(rr-s)/(s-2)+rr*rr*(2-rr))!=0
  t0=F(et)/rr
  xx=((s-4)*z*z+6*z-2*s).roots()
  assert len(xx)==2 and all(m==1 for _,m in xx)
  for j0 in (0,1):
   t=1-t0*xx[j0][0];u=1-t0*xx[1-j0][0]
   assert t!=0 and u!=0 and t!=u
   pp=(3*z*z-4*(t+u)*z+6*t*u).roots()
   assert len(pp)==2 and all(m==1 for _,m in pp)
   for pp0,_ in pp:
    den=(t-pp0)*(pp0-2*u)-pp0*u
    assert den!=0 and pp0 not in (0,t,u,2*u,2*t)
    a=-t*pp0*u/den
    gs=[2*t0,s*t0,F(et),1-t,1-u,1-pp0,1-a]
    def Leg(z):return ((924*z-2772)*z+3150)*z**4-1680*z**3+420*z*z-42*z+1
    aaG=[(prod(F(k)-x for x in gs),(1-F(k))*Leg(F(k))*(F(k)-et))for k in roots if k!=et]
    T0=[[g,h,F(k)*g]for (g,h),k in zip(aaG,[k for k in roots if k!=et])]
    det=lambda M:M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
    assert any(det([T0[i]for i in idx])!=0 for idx in combinations(range(4),3))
    stat+=ff.degree()
 assert stat==64
 print('host residue',et,': 16 full-degree scales, both active orientations and two p roots; 64 inconsistent hulls',flush=True)
for j in (True,False):inspect(j)
