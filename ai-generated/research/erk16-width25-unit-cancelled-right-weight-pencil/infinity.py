#!/usr/bin/env python3
from flint import fmpq_poly,nmod_poly,fq_default_ctx,fq_default_poly_ctx
from itertools import combinations
from math import lcm
p=103
X=fmpq_poly([0,1])
def jac(n):
    a=X**n*(1-X)**(n+1)
    for _ in range(n):a=a.derivative()
    result,r=divmod(a,1-X)
    assert r.is_zero()
    result/=result[n]
    return result
def reduce(j):
    return nmod_poly([int(q.numerator)*pow(int(q.denominator),-1,p)%p for q in j],p)
J,B=map(reduce,[jac(8),jac(7)])
assert J.gcd(B).is_one() and B.gcd(B.derivative()).is_one()
assert B(0)!=0
splitting=lcm(*(q.degree() for q,k in B.factor()[1]))
assert splitting==12
F=fq_default_ctx(p,splitting,fq_type='FQ_NMOD',var='w')
K=fq_default_poly_ctx(F); x=K.gen()
roots=[z for z,m in K([int(c) for c in B]).roots()]
assert len(roots)==7 and len(set(roots))==7 and all(z!=0 for z in roots)
def rat(num,den=1):return F(num)/F(den)
def basis(a,b):
    S=[x*x-rat(6,5)*a*x+rat(3,10)*a*a,
       x**3-rat(6,5)*a*a*x+rat(2,5)*a**3,
       x**4-rat(8,7)*a**3*x+rat(3,7)*a**4]
    U=[rat(1,5)*b-rat(3,20)*a,
       rat(1,6)*b*b+rat(2,15)*a*b-rat(1,5)*a*a,
       rat(1,7)*b**3+rat(5,42)*a*b*b+rat(2,21)*a*a*b-rat(3,14)*a**3]
    pivot=next(j for j in (0,1) if U[j]!=0)
    return [U[pivot]*S[j]-U[j]*S[pivot] for j in range(3) if j!=pivot]
def rank_two(rows):
    return any(u0*v1-u1*v0!=0 for (u0,u1),(v0,v1) in combinations(rows,2))
counts=[0,0,0]
for a in roots:
    for b in roots:
        if b==a:continue
        port=[z for z in roots if z!=a and z!=b]
        Q0,Q1=basis(a,b)
        for cs in combinations(port,2):
            assert rank_two([(Q0(z),Q1(z)) for z in cs]+[(Q0[4],Q1[4])])
            counts[0]+=1
        for cs in combinations(port,3):
            assert rank_two([(Q0(z),Q1(z)) for z in cs])
            counts[1]+=1
    for cs in combinations([z for z in roots if z!=a],3):
        H=K(1)
        for z in cs:H*=x-z
        moments=[sum((H[j]*a**j*rat(1,j+t) for j in range(4)),F(0)) for t in (2,3)]
        assert any(m!=0 for m in moments)
        counts[2]+=1
assert counts==[420,420,140]
assert rat(1,5)*rat(1,7)-rat(1,6)**2!=0
print('B splitting degree',splitting,'and three geometric infinity tests',counts)
print('scaled latest-infinity 2 x 2 moment determinant is a unit')
