#!/usr/bin/env python3
from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly

p=103
X=fmpq_poly([0,1])
C=35*X**3-60*X**2+30*X-4
assert all((X**k*C).integral()(1)==0 for k in (1,2,3))

def jac(n):
    a=(X*(1-X))**(n+1)
    for _ in range(n):a=a.derivative()
    J,rem=divmod(a,X*(1-X)); assert rem.is_zero()
    J/=J[n]
    assert all((X*(1-X)*X**j*J).integral()(1)==0 for j in range(n))
    return nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in J],p)

A,B=jac(6),jac(7)
F=fq_default_ctx(p,2,'w'); K=fq_default_poly_ctx(F); x=K.gen()
S=[s for s,m in (35*x**3-60*x**2+30*x-4).roots()]
assert len(S)==3 and len(set(S))==3 and all(s!=0 and s!=1 for s in S)
S=[F(1)]+S

def ev(f,t):
    return sum((K(int(c))*t**j for j,c in enumerate(f)),K(0))

def determinant(M):
    return (M[0][0]*(M[1][1]*M[2][2]-M[2][1]*M[1][2])
            -M[0][1]*(M[1][0]*M[2][2]-M[2][0]*M[1][2])
            +M[0][2]*(M[1][0]*M[2][1]-M[2][0]*M[1][1]))

rows=[[ev(A,x*s),ev(B,x*s),x*s*ev(B,x*s)] for s in S]
g=K(0)
count=0
for I in combinations(range(4),3):
    D=determinant([rows[i] for i in I])
    D,rem=divmod(D,x**3)
    assert rem.is_zero() and D.degree()==18 and D[0]!=0
    g=g.gcd(D)
    count+=1
assert count==4 and g.is_one()
print('four degree-18 normalized beta grid minors at 103, unit endpoints and gcd one')
