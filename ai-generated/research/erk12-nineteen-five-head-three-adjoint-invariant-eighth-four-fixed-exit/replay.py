#!/usr/bin/env python3
"""Exact two polynomial gates for every oriented split fixed quadruple."""
from itertools import permutations
from math import prod
import sympy as S
R=S.symbols('R'); Q=S.Rational
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1

def calc(u,v,w,m=None):
 def inv(a):
  if m is None: return 1/a
  return pow(int(a)%m,-1,m)
 R0=S.Poly(R,R,modulus=m) if m else S.Poly(R,R,domain=S.QQ)
 one=1; two=2; three=3; c12=inv(2) if m else Q(1,2); c13=inv(3) if m else Q(1,3)
 c14=inv(4) if m else Q(1,4); c15=inv(5) if m else Q(1,5); rho=2*c13
 f=lambda x:x*(x-rho); g=lambda x:x*x*(x-1)*c13
 P=lambda x:x*(x-1)*(x-c12); J=lambda x:x*x*(x-1)**2*c14
 JF=lambda x:x**5*c15-(1+u+v)*x**4*c14+(u+v+u*v)*x**3*c13-u*v*x*x*c12
 r2=-4*inv(u*u*(u-1)); Lu=r2*u*u*(3*c12-u)
 L=lambda x:(x-u)*R0*c12*inv(1-u)+(x-1)*Lu*inv(u-1)
 H=4*u*v-6*u-3*v*v+4*v
 r3=(-L(v)+3*(v-1)*inv(u-c12))*inv(v*v*H)*2*(2*u-1)
 n32=(r3*J(v)+(v-1))*inv(r2*P(u))
 Rn31=3*(r3*g(v)-n32*r2*f(u))
 theta=n32*(u-1)*inv((v-1)*(v-u))
 cs=(1,u,v)
 ls=[(w-a)*(w-b)*inv((y-a)*(y-b)) for i,y in enumerate(cs) for a,b in [tuple(cs[j] for j in range(3) if j!=i)]]
 r4=(ls[0]*R0*JF(1)+ls[1]*r2*JF(u)+ls[2]*r3*JF(v))*inv(JF(w))
 M0=r4*w*w*c12-L(w); M1=r4*w**3*c13-rho*L(w); M2=r4*w**4*c14-L(w)*c12+(w-1)
 ts=[(M2-(a+b)*M1+a*b*M0)*inv((y-a)*(y-b)*y) for i,y in enumerate(cs) for a,b in [tuple(cs[j] for j in range(3) if j!=i)]]
 E1=r3*ts[0]+R0*r3*ts[1]*inv(r2)+R0*ts[2]+4*r3*ls[1]-ls[2]*r3*(Rn31+R0*n32)
 E2=r3*ts[1]*(u-1)*inv(r2)+(v-1)*ts[2]-theta*(w-1)*(w-u)*r3
 return E1,E2,r3,r4, JF(w), H

if __name__ == '__main__':
 for p, expected_roots, expected in (
     (181, [52,81,91,101,130], (39,125,76)),
     (479, [64,163,240,317,416], (405,275,206)),
 ):
  assert 132 % p and 120 % p
  roots=[i for i in range(p) if D(i)%p==0]
  assert roots==expected_roots and len(set(roots))==5 and 0 not in roots
  vals=[]
  for a,b,c,d in permutations(roots,4):
   u,v,w=[i*pow(a,-1,p)%p for i in (b,c,d)]
   assert u not in (0,1,2) and (2*u-1)%p and len({1,u,v,w})==4 and v and w
   E1,E2,r3,r4,H4,H=calc(u,v,w,p)
   assert r3.degree()<=1 and r4.degree()<=1 and H%p and H4%p
   assert (E1.degree(),E2.degree())==(3,2)
   z=int(E1.resultant(E2))%p
   assert z
   vals.append((H%p,H4%p,z))
  assert len(vals)==120 and tuple(prod(t[i] for t in vals)%p for i in range(3))==expected
  print(f'EXACT: {p}, all 120 fixed quadruples, full degrees (3,2), H/H4/resultant products {expected}')
