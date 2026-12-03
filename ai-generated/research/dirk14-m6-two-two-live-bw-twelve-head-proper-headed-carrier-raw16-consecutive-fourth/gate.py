#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=='direct'
def mul(a,b):
 c=[Q(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def I(a,u):
 return sum(r*u**(k+1)/(k+1) for k,r in enumerate(a))
N=0
for x,u,d,S in product(map(Q,(-3,-2,3,4,5)),map(Q,(-7,-2,3,9)),map(Q,(-4,0,7)),map(Q,(-2,1))):
 q=x*x-4*x+1
 y=-x*(x+1)/q
 if u in (0,1,x,y):continue
 mu=q/(10*(x-2)*(2*x-1))
 phi=(6*(1-x)**2*u-x*(1+x))/(5*(x-2)*(2*x-1))
 p3=u*(u-1)*(u-x)
 p4=(u-y)*p3
 if direct:
  p=mul(mul([0,1],[-1,1]),[-x,1])
  primitive=I(p,u)
  weighted=I([0]+p,u)
 else:
  primitive=u**4/4-(1+x)*u**3/3+x*u*u/2
  weighted=u**5/5-(1+x)*u**4/4+x*u**3/3
 assert weighted-phi*primitive==mu*u*p4
 E1=(phi-y)*S-d*p4+(weighted-phi*primitive)
 E2=(u-y-d)*S-d*p4
 assert (u-y-d)*E1-(phi-y)*E2==p4*(d*d-(u-phi+mu*u)*d+mu*u*(u-y))
 assert mu*u*(u-y)!=0
 N+=1
print(f'{N} exact anchored third factors and undivided literal fourth quadratic checks; only no-interposition remains.')
