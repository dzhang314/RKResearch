#!/usr/bin/env python3
"""Exact guarded cubic projections and complete split fixed-root lifts."""
import sympy as S
u,v,x,R=S.symbols('u v x R'); rat=S.Rational
fac=S.factor
f=lambda x:x*(x-rat(2,3));g=lambda x:x*x*(x-1)/3
P=lambda x:x*(x-1)*(x-rat(1,2));J=lambda x:x*x*(x-1)**2/4
r2=-4/(u*u*(u-1)); K=3*u*(1-u)
Lu=fac(r2*u*u*(rat(3,2)-u)); L=lambda y: (y-u)*R/2/(1-u)+(y-1)*Lu/(u-1)
H=4*u*v-6*u-3*v*v+4*v
r3=fac((-L(v)-K*(v-1)/P(u))/(v*v*H/(2*(2*u-1))))
n21=-4/R
n32=fac((r3*J(v)+(v-1))/(r2*P(u)))
n31=fac(3*(r3*g(v)-n32*r2*f(u))/R)
theta=fac(n32*(u-1)/((v-1)*(v-u)))
M0=-L(x); M1=rat(2,3)*M0; M2=x-1+M0/2
cs=[1,u,v]; rs=[R,r2,r3]; ms=[]
for i,y in enumerate(cs):
 a,b=[cs[j] for j in range(3) if j!=i]
 ms.append(fac((M2-(a+b)*M1+a*b*M0)/((y-a)*(y-b))))
ns=[fac(m/(r*y)) for m,r,y in zip(ms,rs,cs)]
def interp(a,b,c):
 return a*(x-u)*(x-v)/((1-u)*(1-v))+b*(x-1)*(x-v)/((u-1)*(u-v))+c*(x-1)*(x-u)/((v-1)*(v-u))
G1=fac(sum(ns)-interp(0,n21,n31+n32))
G2=fac(ns[1]*(u-1)+ns[2]*(v-1)-theta*(x-1)*(x-u))
G3=fac(sum(m*y**3 for m,y in zip(ms,cs))-interp(-R/5,-4-r2*u**5/5,n31*R+n32*r2*u**4-r3*v**5/5))

from itertools import permutations
from math import prod
from sympy.utilities.lambdify import lambdify
G=[S.fraction(y)[0] for y in [G1,G2,G3]]
Avar= S.factor(-r3*v*v*(u-1)**2*H)
guards=[6912*R*u*v*(u-1)**5*H**2*Avar**3,
        -144*R*u*v*(u-1)**3*H**2*Avar]
cubes=[]
for (a,b), guard in zip([(0,1),(1,2)], guards):
 res=S.resultant(G[a],G[b],x)
 q=S.cancel(res/guard)
 num,den=S.fraction(q)
 assert den==1 and S.degree(num,R)==3 and S.cancel(res-guard*num)==0
 cubes.append(num); print('exact quotient',a,b,S.degree(res,R),S.degree(num,R),len(S.Poly(num,R,u,v).terms()),flush=True)
coeffs = [[lambdify((u,v), z, modules='math') for z in S.Poly(F,R).all_coeffs()] for F in cubes]
D=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
for p, expected_roots, expected in ((479, [64,163,240,317,416], 69),
                                    (491, [45,232,246,260,447], 135)):
 assert 132 % p
 roots=[i for i in range(p) if D(i)%p==0]
 assert roots == expected_roots and len(set(roots)) == 5 and 0 not in roots
 vals=[]; hull=[]
 for a,b,c in permutations(roots,3):
  U,V=b*pow(a,-1,p)%p,c*pow(a,-1,p)%p
  assert (4*U*V-6*U-3*V*V+4*V)%p and (2*U-1)%p and (U-2)%p
  pols=[S.Poly.from_list([int(fn(U,V))%p for fn in row],R,modulus=p) for row in coeffs]
  assert [f.degree() for f in pols] == [3,3]
  d=int(pols[0].resultant(pols[1])) % p
  assert d
  vals.append(d)
  for z in (a,b,c):
   hull.append((12*z**5-15*(a+b+c)*z**4+20*(a*b+a*c+b*c)*z**3-30*a*b*c*z*z)%p)
 assert len(vals)==60 and prod(vals)%p==expected
 print(f'EXACT: {p} all 60 full-degree cubic resultants, product {expected}')
 if p==479:
  assert len(hull)==180 and all(hull) and prod(hull)%p==392
  print('EXACT: 479 all 180 repeated-clock primitive reads, product 392')
