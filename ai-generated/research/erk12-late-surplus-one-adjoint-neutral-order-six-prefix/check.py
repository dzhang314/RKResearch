#!/usr/bin/env python3
from itertools import combinations
from math import prod
import sympy as s
y,u=s.symbols('y u')
G=(2*y-1-u)*(5*(2*y-1-u)**2-3*(1-u)**2)
for j in range(3):
 assert s.factor(s.integrate(y**j*G,(y,u,1)))==0
p=1321;D=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
rs=[v for v in range(p) if D(v)%p==0];assert rs==[378,587,661,735,944]
allz=[0,1,*rs];half=[v*pow(2,-1,p)%p for v in rs];Gs={v:s.Poly(G.subs(u,v),y,modulus=p) for v in rs}
assert all(Gs[v].degree()==3 and Gs[v].gcd(Gs[v].diff()).degree()==0 and all(int(Gs[v].eval(k))%p for k in [*allz,*half]) for v in rs)
assert all(Gs[v].gcd(Gs[w]).degree()==0 for v,w in combinations(rs,2))
vals=[]
for S in combinations(allz,5):
 co=s.Poly(prod(y-v for v in S),y).all_coeffs()[::-1]
 for v in rs:
  vals.append(sum(int(b)*(1-pow(v,i+1,p))*pow(i+1,-1,p) for i,b in enumerate(co))%p)
assert len(vals)==105 and all(vals)
print('five mapped Gauss triples: cubic orthogonality, ten pairwise gcds one, all disjoint from seven fixed nodes and five possible half clocks')
print('all 105 degree-five fixed hull integrals nonzero at split prime 1321; product',prod(vals)%p)
