"""Original scalar quadrature and corrected primitive tests at the common fixed field place."""
import sympy as S
from flint import nmod_poly
from itertools import combinations
p=10000019;rs=[6975565,5512784,5000010,4487236,3024455];rho=4417259
iv=lambda y:pow(int(y)%p,-1,p)
q=lambda x,y:x*iv(y)%p
x=nmod_poly([0,1],p)
F=lambda x:x*(132*x**5-330*x**4+300*x**3-120*x**2+20*x-1)%p
J=lambda x:x**3*(3*x*x-15*x+20)*iv(48)%p
IJ=lambda x:x**4*((x-3)**2+1)*iv(96)%p
I1=lambda x:x**4*iv(4)-x**5*iv(5)+x**6*iv(24)
def main():
 assert S.isprime(p) and len(set(rs))==5 and rho*rho%p==15 and all(F(t)==0 and t for t in rs)
 z=S.symbols('z')
 gg=[(1+j*S.sqrt(15)/5)/2 for j in (-1,0,1)]
 for j in (-1,1):
  e=1+j*S.sqrt(15)/5
  avg=S.integrate(z**3*(z-e)**2,(z,0,1))/S.integrate(z**2*(z-e)**2,(z,0,1))
  assert S.simplify(avg-(S.Rational(13,17)-j*2*S.sqrt(15)/85))==0
  assert all(S.simplify(avg-v)!=0 for v in gg)
 print('The two exact Gaussian donor averages 13/17 +/- 2 sqrt(15)/85 are not Gaussian abscissae.')
 n=m=c=0
 for t in rs:
  G=[t*(1+j*rho*iv(5))*iv(2)%p for j in (-1,0,1)];om=[5,8,5]
  for s,e in [(q(e,2),e)for e in G]+[(s,2*s%p)for s in (G[0],G[2])]:
   K=e if s in G else s
   assert len(set([0,*G,K,*rs,1]))==11
   NN=x
   for u in [*G,K]:NN*=x-u
   for W in [*rs,1]:
    for Y in [*rs,1]:
     if Y==t:continue
     w=[]
     for u in G:
      L=(NN*(x-W))//(x-u)
      w.append(q(int(L.integral()(Y)),int(L(u))))
     for i,j in combinations(range(3),2):
      assert (w[i]*om[j]-w[j]*om[i])%p;n+=1
  for s in [G[0],G[2]]:
   e=2*s%p
   for H in set(G)-{s}:
    h=q(H,s)
    lin=lambda aa,bb,r:(aa+(r-2)*q(bb-aa,h-2))%p
    dm=lambda r:lin(3*F(e),q(F(H),J(h)),r)
    for R in rs:assert dm(q(R,s));m+=1
    IS=lambda z:(IJ(z)-q(5,4)*(I1(z)-q(4,5)*h*J(z)))%p
    assert 3*IS(2)%p==h
    ds=lambda r:lin(3*IS(2),q(IS(h),J(h)),r)
    assert IS(q(t,s)) and dm(iv(s)) and (dm(iv(s))*IS(iv(s))-ds(iv(s)))%p;c+=1
 assert (n,m,c)==(2250,100,20)
 print('All 2250 pairs of ordinary Gaussian weights separate the donor quadrature from a non-donor truthful row with at most one prior positive fixed label.')
 print('All 100 interior marker-root comparisons and both first-positive-fixed alternatives for each of 20 final configurations are excluded.')
if __name__=='__main__':main()
