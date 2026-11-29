#!/usr/bin/env python3
"""Build cleared outer and head equations on the explicit rational line; bound ramification."""
import sys,math
from fractions import Fraction
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
import sympy as S
K,t,r=ring('t,r',QQ);one=K.one;zero=K.zero
c=(10*t-6)/3; f=(94*t-13)/117; d=-(one+t)/2
omega=210*c**3-336*c*c+168*c-28
def plus(a,b):
 z=[zero]*max(len(a),len(b))
 for j,x in enumerate(a):z[j]+=x
 for j,x in enumerate(b):z[j]+=x
 return z
def sc(s,a):return [s*x for x in a]
def product(*args):
 z=[one]
 for b in args:
  a=z;z=[zero]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):z[i+j]+=x*y
 return z
def nod(*ls):return product(*[[-x,one]for x in ls])
def mom(q,j=0):return sum((x/(i+j+1)for i,x in enumerate(q)),zero)
def det(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
M=nod(0,0,c,c);JM=[zero]+[x/(i+1)for i,x in enumerate(M)];H=product(nod(0,c),[c*(c-1),c*(omega-1)+2])
vs=[JM,product(nod(f),M),product(nod(f),H)]
L=[[mom(product(nod(1),v),j)for j in range(4)]for v in vs];F=[(-1)**j*det(*[z[:j]+z[j+1:]for z in L])for j in range(4)]
denom=math.lcm(*[int(x.denominator)for z in F for x in z.values()])
gcd=math.gcd(*[int(x*denom)for z in F for x in z.values()])
F=[z*denom/gcd for z in F];F3=F[3];U=sum((v*r**j for j,v in enumerate(F)),zero)
T=product(nod(f),[F3*r*r+F[2]*r+F[1],F3*r+F[2],F3]);B=nod(0,1,c)
kd=1+omega*d; dep=product(nod(d),[d-c,kd])
E=product(B,T,dep);E0,E1=mom(E),mom(E,1);p0=d*(c-d)*mom(product(B,T,nod(r,c)))
X,Y,Z=E0*r*c*c-2*p0*c,E0*(-r*c-c*c)+E1*c+(c+2)*p0,-E1*r*c*c+p0*c*c
V=[75*c**3-108*c*c+45*c-5,-3*(175*c**3-244*c*c+97*c-10),3*(350*c**3-476*c*c+183*c-18),-15*(42*c**3-56*c*c+21*c-2)]
phi=product(nod(1,c),dep,plus(sc(T[0],V),sc(-V[0],T)))
l0,l1,l2=[mom(phi,j) for j in range(3)]
Delta=X*l0+Y*l1; S0=Y*l2-Z*l0; P0=-Z*l1-X*l2
rad=S0*S0-4*P0*Delta
def deg(z):return int(z.degree(t)),int(z.degree(r))
print('bidegrees (t,R): F',deg(U),'first row',[deg(z)for z in [X,Y,Z]],'second row',[deg(z)for z in [-l1,l0,l2]],'Cramer',[deg(z)for z in [Delta,S0,P0]],'radicand',deg(rad),flush=True)
assert deg(U)<=(10,3) and all(z.degree(t)<=19 and z.degree(r)<=3 for z in [X,Y,Z]) and all(z.degree(t)<=20 and z.degree(r)<=2 for z in [-l1,l0,l2])
# The resultant is certainly not zero: specializing at t=0 gives the field-valued
# nonzero head discriminant and nonzero head pivot checked in the common-fibre audit.
# Twice area of the rectangles (mixed bidegree), via the Sylvester determinant.
N=deg(U)[0]*deg(rad)[1]+deg(U)[1]*deg(rad)[0]
disc=F[1]**2*F[2]**2-4*F[0]*F[2]**3-4*F[1]**3*F[3]-27*F[0]**2*F[3]**2+18*F[0]*F[1]*F[2]*F[3]
Tvar=S.symbols('t');toS=lambda z:S.Poly.from_dict({(k[0],):S.Rational(v.numerator,v.denominator)for k,v in z.items()},(Tvar,),domain=S.QQ)
badouter=toS(disc*F[3]).sqf_part();nouter=badouter.degree()
print('disc degree',deg(disc),'leading degree',deg(F[3]),'outer branch base exclusion incl infinity <=',nouter+1,'radicand norm degree <=',N,flush=True)
R0=nouter+1+N;G=(2-2*12+11*R0)//2
print('total candidate t-sites <=',R0,'smooth projective curve genus <=',G,flush=True)
if '--exact-norm' in sys.argv:
 # Interpolating integer resultant at degree+1 sites avoids bivariate coefficient blowup.
 # The two independent primitive scalings change its resultant only by constant.
 def coeffs(z):
  dens=math.lcm(*(int(v.denominator)for v in z.values()));gg=math.gcd(*(int(v*dens)for v in z.values()))
  A=[[0]*(int(z.degree(t))+1)for j in range(int(z.degree(r))+1)]
  for (i,j),v in z.items():A[j][i]=int(v*dens)//gg
  return A
 def ev(z,x):
  y=0
  for a in reversed(z):y=y*x+a
  return y
 AU,AH=coeffs(U),coeffs(rad);y=S.symbols('y')
 def calc(k):
  a=[ev(z,k) for z in AU];b=[ev(z,k)for z in AH]
  assert a[-1] and b[-1],('change interpolation offset',k)
  return int(S.Poly.from_list(a[::-1],y).resultant(S.Poly.from_list(b[::-1],y)))
 offset=1000
 tab=[calc(k)for k in range(offset,offset+N+1)]; first=[]
 while tab:
  first.append(tab[0]);tab=[b-a for a,b in zip(tab,tab[1:])]
 A=S.Poly(0,Tvar,domain=S.QQ);fac=S.Poly(1,Tvar,domain=S.QQ)
 for k,z in enumerate(first):
  A+=fac*z
  fac=fac*S.Poly(Tvar-(offset+k),Tvar,domain=S.QQ).mul_ground(S.Rational(1,k+1))
 assert A.eval(offset+N+1)==calc(offset+N+1)
 print('primitive norm degree',A.degree(),flush=True)
 A=A.clear_denoms(convert=True)[1].primitive()[1];sq=A.sqf_part()
 union=(sq*badouter).sqf_part().degree()
 print('norm square-free support',sq.degree(),'finite union',union,'genus upper',(2-24+11*(union+1))//2,flush=True)

 print('outer discriminant squarefree',toS(disc).sqf_part().degree(),'coprime to lc',toS(disc).gcd(toS(F[3])).degree(),'full degree at infinity',toS(disc).degree(),flush=True)
 qsq=A.sqf_list()[1]
 print('norm valuations (k,degree,disc overlap, lc overlap)',[(k,q.degree(),q.gcd(toS(disc)).degree(),q.gcd(toS(F[3])).degree())for q,k in qsq],flush=True)
