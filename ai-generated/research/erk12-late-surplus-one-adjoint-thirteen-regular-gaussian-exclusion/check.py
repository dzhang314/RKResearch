"""Exact cofactors and two quadratic determinant constraints at a good place of the fixed field."""
from pathlib import Path
import runpy,itertools
from collections import Counter
from flint import fq_default_ctx,fq_default_poly_ctx
old=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/check.py'))
s,p=old['s'],old['p'];K=fq_default_ctx(p,2,'a');R=fq_default_poly_ctx(K);X=R.gen();o=K(0);unit=K(1)
red=lambda v:K(int(s['red'](v)[0]))
F=lambda u:u*(132*u**5-330*u**4+300*u**3-120*u**2+20*u-1)
P=lambda z:z*z*(z-2)/4;B=lambda z:(z-2)*P(z)
J=lambda z:z**3*(3*z*z-15*z+20)/48;D0=lambda z:-z*z/4-5*z/4+K(7)/2
Kv=lambda z:J(z)+D0(z)*P(z)
from functools import lru_cache
@lru_cache(None)
def permutations(n):return [(pi,(-1)**sum(pi[i]>pi[j] for i in range(n) for j in range(i+1,n))) for pi in itertools.permutations(range(n))]
def det(M):
 n=len(M);v=o
 for pi,sg in permutations(n):
  a=unit
  for i,j in enumerate(pi):a*=M[i][j]
  v+=a*sg
 return v
def interp(ys):
 out=R.zero()
 for j,y in enumerate(ys):
  q=R.one()
  for k in range(len(ys)):
   if k!=j:q=q*(X-k)/K(j-k)
  out+=q*y
 return out
def nonfixed():
 # Reuse only the determinant primitive; this packet constructs its own ten clock assignments.
 earlier=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/check.py'))
 Xp,rat,cof,dot=(earlier[k] for k in ('X','ratio','cof','dot'))
 ct=0
 for t0 in s['roots']:
  G=[int(s['red'](u)[0]) for u in s['gauss'](t0)]
  for ss in (G[0],G[2]):
   E=2*ss%p;wg=[om*u**2*(u-E)**2%p for u,om in zip(G,(5,8,5))]
   H=rat(dot(wg,G),sum(wg));a,c=[u for u in G if u!=ss]
   xs=[rat(u,ss) for u in (ss,E,H,a,c)];h=xs[2]
   assert len(set([0,*xs]))==6
   L=(Xp-h)*Xp**2*(Xp-2)**2*rat(1,4);g=[int(L(x)) for x in xs]
   fl=[F(ss*x)%p for x in xs]
   M=[g,[x*y%p for x,y in zip(xs,g)],fl,[int(L.integral()(x)) for x in xs]]
   l=cof(M);assert any(l) and not any(dot(r,l) for r in M)
   lj=[]
   for a in xs:
    T=Xp*rat(1,a)
    for b in xs:
     if a!=b:T=T*(Xp-b)*rat(1,a-b)
    assert [int(T(x)) for x in xs]==[int(x==a) for x in xs]
    lj.append(dot(l,[int(T.integral()(x)) for x in xs]))
   om=[(5,8,5)[G.index(x*ss%p)] if x*ss%p in G else 0 for x in xs]
   N=[l,[x*y%p for x,y in zip(xs,l)],lj,om]
   assert any(cof(N)) and not any(dot(r,g) for r in N)
   ct+=1
 assert ct==10
 print('Nonfixed varying label: ten donor/outer-first profiles, both 4-by-5 ranks are four in each.')
def fixed():
 ct=Counter()
 for tt in s['roots']:
  t=red(tt);G=list(map(red,s['gauss'](tt)))
  for hh in s['roots']:
   H=red(hh)
   if H==t:continue
   r=H/t
   eq=(K(1)/4-r/3)*X**2+(-K(2)/5+r/2)*X+K(1)/6-r/5
   assert eq.degree()==2;rr=eq.roots();assert len(rr)==2 and all(m==1 for _,m in rr)
   for q,mul in rr:
    E=t*q;ss=E/2;raw=[ss,E,*G];xs=[u/ss for u in raw];h=H/ss;tN=t/ss
    assert all(x!=o for x in xs) and len(set([o,h,*xs]))==7 and E not in list(map(red,s['fixed']))
    w=[0,0,5,8,5];g=[(z-h)*B(z) for z in xs];Dg=[z*y for z,y in zip(xs,g)]
    fp=[F(x) for x in raw]
    Sp=(X-h)*X**2*(X-2)**2/K(4);I=R([o]+[Sp[j]/K(j+1) for j in range(Sp.degree()+1)])
    assert I(tN)==0 and I(h)!=o and h not in (o,K(2))
    for late in (2,3,4):
     def vec(l,kind):
      beta=J(h)*l+D0(h);kappa=beta/(h-2);m=[Kv(z)-kappa*B(z) for z in xs]
      m[late]=-sum((w[i]*m[i] for i in (2,3,4) if i!=late),o)/w[late]
      if kind=='fixed':yy=fp
      elif kind=='prim':yy=[I(z)-(l*I(h)/(h-2))*B(z) for z in xs]
      return det([g,Dg,m,[x*y for x,y in zip(xs,m)],yy])
     fs=[interp([vec(K(l),kind) for l in range(n+1)]) for kind,n in [('fixed',2),('prim',3)]]
     gg=fs[0].gcd(fs[1]);ct[tuple(f.degree() for f in fs)+(gg.degree(),)]+=1
     assert fs[0].degree()==2 and gg.degree()==0
 assert ct=={(2,2,0):120}
 print('Fixed varying label: 20 ordered pairs of fixed interiors, two distinct scale roots at each, three possible last Gaussian labels.')
 print('All 120 systems have a quadratic endpoint-marker determinant with unit leading coefficient and a coprime corrected-primitive determinant.')
if __name__=='__main__':nonfixed();fixed()
