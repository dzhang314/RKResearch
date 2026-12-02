"""Exact fixed degree-six versus degree-264 elimination at two split primes."""
from fractions import Fraction as Q
from itertools import permutations
from math import prod
from flint import nmod_mpoly_ctx, nmod_poly,nmod_mat
import sys
sys.dont_write_bytecode=True
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec

source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = spec_from_file_location("packed_donors", source)
R = module_from_spec(spec)
spec.loader.exec_module(R)
ROOTS = {1013: (347,468,507,546,667), 1549: (238,392,775,1158,1312)}
def build(prime,p):
 R.SPLITS[prime]=ROOTS[prime]
 xs,card,f,U=R.fixed(prime)
 JF={z:R.J(R.divlin(R.F,z)) for z in xs}
 W={k:R.unit(R.ev(R.J(card[k]),1),prime) for k in xs}
 hs=tuple(k for k in xs if k!=p)
 P=nmod_mpoly_ctx.get(('l','x'),prime)
 l,x=P.gens(); delta=1-x
 md=lambda u:R.md(u,prime)
 Hp={z:prod(z-j for j in hs if j!=z) for z in hs}
 Qh=[1]
 for z in hs:Qh=R.mul_lin(Qh,z-1)
 A0=0; p0=[]
 for j in range(4):
  A0=(Qh[j]*delta**j-(j+1+l)*A0)*md(Q(1,j+2))
  p0.append(A0*delta**(3-j))
 E=(5+l)*A0-delta**4
 assert E.degrees()==(4,4)
 E=E*pow(int(E.to_dict()[(4,0)]),-1,prime)
 h={k:sum(p0[j]*(k-1)**j for j in range(4)) for k in hs}
 def poly_d(k): return sum(j*p0[j]*(k-1)**(j-1) for j in range(1,4))
 A={k:poly_d(k)+md(Q(2,k-1))*h[k] for k in hs}
 B=nmod_mat([[md(Q(1,k-z) if k!=z else Q(1,k*(1-k))+Q(1,k-p))for z in hs]for k in hs],prime)
 BI=B.inv()
 S={k:sum(int(BI[i,j])*prod(A[z] for z in hs if z!=h0) for j,h0 in enumerate(hs)) for i,k in enumerate(hs)}
 V={k:sum(int(BI[i,j])*h0*prod(A[z] for z in hs if z!=h0) for j,h0 in enumerate(hs)) for i,k in enumerate(hs)}
 cardh={z:[md(c) for c in R.interp(hs,[int(y==z) for y in hs],prime)] for z in hs}
 ls=[sum(cardh[k][i]*A[k]*S[k] for k in hs)%E for i in range(4)]
 ms=[sum(cardh[k][i]*A[k]*V[k] for k in hs)%E for i in range(4)]
 assert ls[3].is_zero() and ms[3].is_zero()
 Z=ls[1]*ms[2]-ls[2]*ms[1]; Y=ls[0]*ms[2]-ls[2]*ms[0]; M=ls[0]*ms[1]-ls[1]*ms[0]
 F=(Z*M-Y*Y)%E
 C={k:132*k*k*(k-p)**2*Hp[k]**2 for k in hs}
 beta={k:C[k]*(Z*V[k]+Y*S[k])%E for k in hs}
 # True guard, after multiplying beta by one common nonzero scale.
 aGuard=prod(A[k] for k in hs)%E
 K=lambda k,z:md((R.ev(JF[z],k)/f[k]-R.ev(JF[z],p)/f[p])/R.ev(R.derivative(R.F),z))
 def scalars(a,b,c,d):
  zz=(a,b,c,d); y={z:1-z for z in zz}; gamma=Q(2*y[d],3)
  r={z:W[z]*y[z] for z in zz}; t={z:r[z]*(y[z]-gamma) for z in zz}
  FF={z:W[z]*y[z]**2/2 for z in zz}; QQ={z:W[z]*y[z]**2*(y[z]-y[d])/3 for z in zz}
  dd=R.unit(r[c]*t[d]-r[d]*t[c],prime)
  solve=lambda u,v: (u*md(t[d]/dd)-v*md(r[d]/dd),v*md(r[c]/dd)-u*md(t[c]/dd))
  gd=-FF[d]; gc=W[c]*y[c]**2*(Q(y[c],y[d])-Q(3,2))
  Wdc=W[c]*y[c]**2*(y[c]-y[d])/R.unit(W[d]*y[d]**2,prime)
  def ell(z):return md(Q(z-d,c-d)*gc)*beta[c]+md(Q(z-c,d-c)*gd)*beta[d]
  Wcb,Wdb=solve(md(FF[b])*beta[b]+ell(b),md(QQ[b])*beta[b])
  Vb=md(gc)*Wcb+md(gd)*Wdb
  Vc=md(gd*Wdc)*beta[c]
  ith=(b,c,d)
  def interp(ys):
   return sum(ys[z]*md(prod(Q(a-y,z-y) for y in ith if y!=z)) for z in ith)
  Va=interp({b:Vb,c:Vc,d:0})
  pAl=-sum(cardh[z][3]*beta[z]*K(a,z) for z in zz)
  pBa= -interp({z:beta[z]*K(b,z) for z in ith})+md(Q(b-p,a-p)*(a-b)*(a-c)*(a-d))*pAl
  Wba=md(f[b])*(pBa+beta[a]*K(b,a))
  Wca,Wda=solve(md(FF[a])*beta[a]+ell(a)-md(r[b])*Wba,md(QQ[a])*beta[a]-md(t[b])*Wba)
  G=(beta[b]*(Va-md(gc)*Wca-md(gd)*Wda)-ell(b)*Wba)%E
  return G
 def uni(up):
  assert up.degrees()[0]==0
  cc=[0]*(up.degrees()[1]+1)
  for (i,j),v in up.to_dict().items(): assert i==0; cc[j]=int(v)
  return nmod_poly(cc,prime)
 def norm(f):return uni(E.resultant(f,0))
 return locals()


def test(prime, expected_boundary, expected_resultant):
 out=[]; boundaries=[]
 for p in ROOTS[prime]:
  C=build(prime,p); hs=C['hs']; xx=nmod_poly([0,1],prime)
  RF=C['norm'](C['F']); RA=C['norm'](C['aGuard'])
  assert (RF.degree(),RA.degree())==(192,48)
  den=RA**3*(xx-1)**30*prod((xx-k)**3 for k in hs)
  rest,rem=divmod(RF,den)
  assert rem.is_zero() and rest.degree()==6
  def specialize_k(poly, x0):
   array=[0]*(poly.degrees()[0]+1)
   for (i,j),v in poly.to_dict().items(): array[i]=(array[i]+int(v)*pow(x0,j,prime))%prime
   return nmod_poly(array,prime)
  for k in hs:
   d=specialize_k(C['E'],k)
   assert d.degree()==4 and d[0]==0 and d[1]
   H0=d//xx
   assert H0.gcd(prod(specialize_k(C['A'][z],k) for z in hs)).is_constant()
   reads=[specialize_k(C['h'][z],k)[0] for z in hs if z!=k]
   assert all(reads)
   boundaries.append(int(d[1])*prod(map(int,reads))%prime)
  for order in permutations(hs):
   RG=C['norm'](C['scalars'](*order))
   assert RG.degree()==264
   res=int(rest.resultant(RG))
   assert res % prime
   out.append(res)
 assert len(boundaries)==20 and len(out)==120
 assert prod(boundaries)%prime==expected_boundary
 assert prod(out)%prime==expected_resultant
 print(f"20 exact boundary guards {expected_boundary}; 120 sextic/resultant gates {expected_resultant} mod {prime}")


if __name__=="__main__":
 test(1013,174,171)
 test(1549,1245,748)
