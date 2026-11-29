"""Exhaustion of the entire real (also characteristic-zero) strict ten-stage star chart."""
import sys
sys.dont_write_bytecode=True
from field import *
from head import sides
from origin import valmat,ords
from functools import reduce
def evals(f,j,v,mod):
 h=zero
 for i in range(f.degrees()[j],-1,-1):h=mod(red(h*v+coeff(f,j,i)))
 return h
def quo_at_s(F,v,mod):
 a=[coeff(F,4,j) for j in range(F.degrees()[4]+1)];h=zero;qs=[]
 for j in reversed(range(len(a))):
  h=mod(red(h*v+a[j]))
  if j:qs.append(h)
 return h,sum((q*s**j for j,q in enumerate(qs[::-1])),zero)
def zbound(F,Q):
 n,m=F.degrees()[3],Q.degrees()[3];a=[coeff(F,3,i).degrees()[4] for i in reversed(range(n+1))];b=[coeff(Q,3,i).degrees()[4] for i in reversed(range(m+1))]
 S=[[-1]*i+a+[-1]*(m-i-1) for i in range(m)]+[[-1]*i+b+[-1]*(n-i-1) for i in range(n)]
 D={0:0}
 for line in S:
  Z={}
  for mask,v in D.items():
   for i,n0 in enumerate(line):
    if n0>=0 and not mask&(1<<i):k=mask|(1<<i);Z[k]=max(Z.get(k,-1),v+n0)
  D=Z
 return D[(1<<(m+n))-1]
class Gates:
 def __init__(self,p,tt,uu):
  self.p=p;self.tt=tt;self.uu=uu
 def m(self,h):return modP(h,self.p,self.tt,self.uu)
 def u(self,h):return uni(self.m(h),self.p)
 def rr(self,f,h,j=1):return uni(self.m(f).resultant(self.m(h),j),self.p)
 def lc(self,f,j):return uni(f.context().from_dict({(e[0],0,0):v for e,v in f.to_dict().items() if e[j]==f.degrees()[j]}),self.p)
 def unit(self,G,P,tag):
  g0=self.u(G);assert g0.degree()==G.degrees()[2]
  p0=P%g0;h,a,b=g0.xgcd(p0);assert h==1 and a*g0+b*p0==1
  sq=[[int(v) for v in f.coeffs()] for f in (g0,p0,a,b)]
  dig=sha256((';'.join(','.join(map(str,z)) for z in sq)).encode()).hexdigest()
  print('unit',self.p,tag,'deg/LC',g0.degree(),int(g0.leading_coefficient()),p0.degree(),int(p0.leading_coefficient()),'digest',dig,flush=True)
  if self.p==1129 and args.vectors:print('VECTOR',tag,residues(sq,self.p))
def main():
 big,J,P9,P4,Lt=setup();assert (P9.degrees()[2],P4.degrees()[2])==(9,4)
 pq,py,E,gr,gy=sides();Gu39=gr.factor()[1][0][0];Gu30=next(f for f,n in gy.factor()[1] if f.degree()==30)
 G1,s1=rankzero()[1];G39,G30=map(lft,(Gu39,Gu30));G12=lft(G1)
 Gs=[G39,G30,G12,P9,P4];dimen=[39,30,12,9,4];assert [f.degrees()[2] for f in Gs]==dimen
 Gs=[mon(h) for h in Gs];G39,G30,G12,P9,P4=Gs
 for j,G in enumerate(Gs):
  assert coeff(G,2,0) and kgcd(G,coeff_d(G,2))==1
  for G0 in Gs[:j]:assert kgcd(G,G0)==1
 print('five squarefree pairwise-coprime nonzero gamma factors, degrees',dimen,flush=True)
 M,guards,(A,B,H,x,q,c),D,E,_=cal();W6=monic()
 Sy=[mat_minor(M[0],M[4],W6),mat_minor(M[3],M[4],W6),mat_minor(M[0],M[1],M[2]),mat_minor(M[0],M[1],M[3])]
 dr=[ords(f) for f in Sy];sb=[zbound(Sy[i],Sy[i+1]) for i in (0,2)]
 assert 12*(2*dr[0]+dr[1])>=28 and 12*(4*dr[2]+3*dr[3])>=28
 print('raw minors gamma valuations',dr,'weighted s-degree bounds of raw determinants',sb,flush=True)
 assert sb[0]<=120 and sb[1]<=159
 assert valmat(big,J,12)==(28,[4,4,4,4,3,3,2,2,1,1])
 print('all three original large-component projectors divisible by the strict-diagonal gamma^28')
 probes=[Gates(*pt) for pt in ((1129,203,238),(1783,79,191))]
 for G,U,Ss,label in [(G39,Gu39,E,'slope39'),(G30,Gu30,py,'fourhead30'),(G12,G1,None,'fourth12')]:
  mod,sd=alg(G);sv=lft(s1) if Ss is None else lft(-pgcd(pcoeff(pq,U),pcoeff(Ss,U),U)[0])
  if Ss is not None:
   v=pgcd(pcoeff(pq,U),pcoeff(Ss,U),U);assert len(v)==2 and v[1]==1
  r0,C0=quo_at_s(big,sv,mod);rj,C1=quo_at_s(J,sv,mod)
  assert not r0 and not rj and C0.degrees()[4]==11
  for f in Sy:assert not evals(coeff(f,3,0),4,sv,mod)
  if label=='slope39':assert not evals(E,4,sv,mod)
  if label=='fourth12':assert not evals(H,4,sv,mod)
  cross=evals(red(M[4][1]*W6[2]-M[4][2]*W6[1]),4,sv,mod) if label=='fourhead30' else None
  for p in probes:
   assert p.m(C0).degrees()[1]==11 and p.m(J).degrees()[1]==21
   p.unit(G,p.rr(C0,J),label)
   if cross is not None:p.unit(G,p.u(cross),'fourhead30-rank')
  print(label,'exact finite spurious clock and z=0, all three actual projections vanish; every true fourth would equal this forbidden value',flush=True)
 # Degree-nine affine tail and its two forbidden D(s) roots.
 mod,sd=alg(P9);d0=mod(D);ivd=minv(coeff(d0,4,2),P9);d0=mod(red(ivd*d0));assert d0.degrees()[4]==2 and coeff(d0,4,2)==1
 q0,r0=sd(mod(big),d0);q1,r1=sd(mod(J),d0);assert not r0 and not r1 and q0.degrees()[4]==10
 assert kgcd(mod(red(coeff(d0,4,1)**2-4*coeff(d0,4,0))),P9)==1
 gden=mod(red(g*ev(L4,x)));invden=minv(gden,P9)
 Delta=red(g*g*(B-A)*(s-A)*(s-B)*H)
 zz=sd(mod(red(Delta*Lt(x)*invden)),d0)[1];rd0=lambda v:sd(mod(v),d0)[1]
 for f in Sy:assert not evals(f,3,zz,rd0)
 for p in probes:
  C0=p.m(q0);g9=p.m(P9);jj=p.m(J)
  assert C0.degrees()[1]==10 and p.u(P9).gcd(p.lc(C0,1))==1
  QZ=p.m(Sy[0]).resultant(p.m(Sy[1]),2)
  co=(jj+QZ)%g9;assert co.degrees()[1]>=21
  # Monic leading of C0 is a unit on the full gamma algebra, so fixed padding of co is harmless for a unit test.
  w=uni(C0.resultant(co,1),p.p)*p.lc(C0,1)**(122-co.degrees()[1]);p.unit(P9,w,'affine9')
 print('affine9: 2 distinct exact forbidden D(s) spots over each gamma root; a true root off D is impossible',flush=True)
 # Reversal t=1/s. The two clock polys have one common infinitesimal root modulo P4^2.
 mod,sd=alg(P4);F=mod(big);Q0=mod(J);assert F.degrees()[4]==11 and Q0.degrees()[4]==20
 top,low=coeff(big,4,12),coeff(big,4,11)
 assert not mod(top)
 P42=red(P4*P4);m42,_=alg(P42);ii=minv(low,P42);ht=m42(red(-top*ii))
 assert ht and not mod(ht) and not m42(red(ht*ht))
 for poly,n in [(big,12),(J,21)]:assert not m42(red(coeff(poly,4,n)+coeff(poly,4,n-1)*ht))
 for p in probes:
  assert p.m(F).degrees()[1]==11 and p.m(Q0).degrees()[1]==20
  p.unit(P4,p.rr(F,Q0),'infinity4')
 print('infinity4: twice in each characteristic-zero projection; after the genuine two leading losses, no finite common fourth',flush=True)
 assert 28+39+30+12+2*9+2*4==135
 print('Exact nonphysical divisor degree 135 exhausts the characteristic-zero joint bound 135; no true star tableau.')
def coeff_d(f,i):
 return sum((j*coeff(f,i,j)*C.gens()[i]**(j-1) for j in range(1,f.degrees()[i]+1)),zero)
if __name__=='__main__':main()
