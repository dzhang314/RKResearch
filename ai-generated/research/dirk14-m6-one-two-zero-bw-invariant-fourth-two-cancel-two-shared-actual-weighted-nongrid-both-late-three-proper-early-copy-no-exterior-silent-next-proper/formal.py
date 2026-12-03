#!/usr/bin/env python3
"""Exact primitive cardinal and symmetric quartic determinant identities."""
from flint import fmpq_mpoly_ctx
from itertools import permutations
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
C=fmpq_mpoly_ctx.get(('a','b','c','r','z','x'))
a,b,c,r,z,x=C.gens()
def integ(poly,clock):
    out=C.constant(0)
    for ex,v in poly.to_dict().items():
        j=ex[5]+1
        out+=C.from_dict({ex[:5]+(0,):v/j})*clock**j
    return out
T=(a,b,c)
A=[];B=[];D=[]
for j,t in enumerate(T):
    u,v=tuple(s for i,s in enumerate(T) if i!=j)
    E=-3*z*z+5*(u+v)*z-10*u*v
    F=-2*r**3+3*(u+v+z)*r*r-5*(u*v+u*z+v*z)*r+10*u*v*z
    assert integ(x*(x-u)*(x-v)*(x-z),z)==z**3*E/60
    assert integ(x*(x-u)*(x-v)*(x-r)*(x-z),r)==r**3*F/60
    A.append((t-r)*E);B.append(F);D.append((t-r)*F)
R=(A,B,D)
if direct:
    S=A[0]*(B[1]*D[2]-B[2]*D[1])-A[1]*(B[0]*D[2]-B[2]*D[0])+A[2]*(B[0]*D[1]-B[1]*D[0])
else:
    S=sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))*prod(R[i][p[i]] for i in range(3))
          for p in permutations(range(3)))
s=a+b+c;t=a*b+a*c+b*c;h=a*b*c
q=(140*h*r**4-90*t*r**5+60*s*r**6-40*r**7,
   -700*h*r**3+425*t*r**4-270*s*r**5+170*r**6,
   1300*h*r*r-745*t*r**3+447*s*r**4-260*r**5,
   -1050*h*r+565*t*r*r-315*s*r**3+162*r**4,
   300*h-150*t*r+75*s*r*r-30*r**3)
assert S==(a-b)*(a-c)*(b-c)*sum(u*z**k for k,u in enumerate(q))
print("Exact two anchored primitives and the characteristic-zero quartic verified.")

