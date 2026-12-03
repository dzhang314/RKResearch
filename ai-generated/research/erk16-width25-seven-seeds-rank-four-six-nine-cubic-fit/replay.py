#!/usr/bin/env python3
"""Fixed exact Hankel projections for the true-origin cubic fit."""
from math import gcd, lcm
from flint import fmpq, fmpq_mpoly_ctx, fmpz, fmpz_poly, nmod_mpoly_ctx

p=103
R=fmpq
A=fmpq_mpoly_ctx.get(('a','r','x'))
a,r,x=A.gens()
zero=A.constant(0)
b=a*r
T2=r*R(1,5)-R(3,20)
T3=r*r*R(1,6)+2*r*R(1,15)-R(1,5)
S2=x*x-6*R(1,5)*a*x+3*R(1,10)*a*a
S3=x**3-6*R(1,5)*a*a*x+2*R(1,5)*a**3
Q=a*T3*S2-T2*S3
G=Q*(x-a)*(x-b)
M=[sum((c*a**i*r**k*R(1,(m+j+2)*(m+j+3))
        for (i,k,m),c in G.to_dict().items()),zero) for j in range(9)]


def determinant(mat):
    if len(mat)==1:return mat[0][0]
    return sum(((-1)**j*c*determinant([row[:j]+row[j+1:] for row in mat[1:]])
                for j,c in enumerate(mat[0]) if c!=0),zero)


def integer_coeff(poly):
    d,n,k=poly.degrees()
    assert (d,n,k)==(20,12,0)
    num=poly.to_dict()
    D=lcm(*(int(c.denominator) for c in num.values()))
    num={ind:int(c*D) for ind,c in num.items()}
    common=gcd(*num.values())
    assert D%p and common%p
    return [fmpz_poly([num.get((i,j,0),0)//common for i in range(d+1)])
            for j in range(n+1)]


def fixed(f,g,m,n):
    i,j=f.degree(),g.degree()
    if i<0 or j<0 or (i<m and j<n):return fmpz(0)
    R=f.resultant(g)
    if i<m:R*=(-1)**(n*(m-i))*g[n]**(m-i)
    if j<n:R*=f[m]**(n-j)
    return R


def interpolate(vals):
    fac=fmpz(1)
    coeff=[]
    for k in range(len(vals)):
        c,rem=divmod(vals[0],fac)
        assert rem==0
        coeff.append(c)
        vals=[y-x for x,y in zip(vals,vals[1:])]
        fac*=k+1
    f=fmpz_poly()
    for k,c in reversed(list(enumerate(coeff))):
        f=f*fmpz_poly([-k,1])+c
    return f


indices=[(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4)]
I=[integer_coeff(determinant([[M[i+j] for j in range(4)] for i in rows]))
   for rows in indices]
g=fmpz_poly()
degrees=[]
for j in (1,2,3):
    def value(t):
        return fixed(fmpz_poly([c(t) for c in I[0]]),
                     fmpz_poly([c(t) for c in I[j]]),12,12)
    R=interpolate([value(t) for t in range(481)])
    assert R(-1)==value(-1) and R(481)==value(481)
    g=g.gcd(R)
    degrees.append((R.degree(),g.degree()))
assert degrees==[(400,400),(400,200),(400,80)]
assert g//gcd(*(int(c) for c in g.coeffs()))==fmpz_poly([0,1])**80
print('exact QQ fixed projections (degree, gcd degree)',degrees,'primitive gcd a^80')

C=nmod_mpoly_ctx.get(('a','r'),p)
a,r=C.gens()
J=[sum((int(c)*a**i*r**j for j,f in enumerate(fs) for i,c in enumerate(f)),
       C.constant(0)) for fs in I]
D=[J[0].resultant(J[j],'r') for j in (1,2,3)]
assert [q.degrees() for q in D]==[(400,0)]*3
assert D[0].gcd(D[1]).gcd(D[2])==a**80
print('103 fixed projection degrees 400/400/400 and gcd a^80')
