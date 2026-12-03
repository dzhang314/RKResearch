#!/usr/bin/env python3
from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly
p=103
X=fmpq_poly([0,1])
T=(X*(1-X))**8
for _ in range(7): T=T.derivative()
J,r=divmod(T,X*(1-X))
assert r.is_zero()
J/=J[7]
assert J(1-X)==-J
assert all((X*(1-X)*X**k*J).integral()(1)==0 for k in range(7))
D=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in J],p)
assert D.gcd(D.derivative()).is_one() and D(0)!=0 and D(1)!=0
F=fq_default_ctx(p,4,'w')
K=fq_default_poly_ctx(F); x=K.gen()
nodes=[a for a,m in K([int(c) for c in D]).roots()]
assert len(nodes)==7 and len(set(nodes))==7

def hull(ls):
    f=K(1)
    for a in ls:f*=x-a
    return f

def primitive(f,j):
    return K([F(0)]*(j+1)+[c*F(pow(k+j+1,-1,p)) for k,c in enumerate(f)])

count=0
for ls in combinations(nodes,5):
    I=primitive(hull(ls),1)
    for a in nodes+[F(1)]:
        assert I(a)!=0
        count+=1
assert count==168
print('168 nonzero weighted reflected hull integrals at fixed Lobatto labels')

count=0
grid=[F(0)]+nodes
for a in grid:
    I=primitive(hull([u for u in grid if u!=a]),0)
    for b in nodes:
        assert I(b)!=0
        count+=1
assert count==56
print('56 nonzero first-eight-node cardinal numerators at internal outputs')
