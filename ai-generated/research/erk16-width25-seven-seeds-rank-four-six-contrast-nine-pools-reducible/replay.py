#!/usr/bin/env python3
from itertools import combinations, permutations
from math import lcm
from functools import reduce
from flint import fmpq_poly, nmod_poly, fq_default_ctx, fq_default_poly_ctx

p=103
X=fmpq_poly([0,1])
B=(X*(1-X))**8
for _ in range(7): B=B.derivative()
B,rem=divmod(B,X*(1-X))
assert rem.is_zero()
B/=B[7]
assert all((X*(1-X)*X**j*B).integral()(1)==0 for j in range(7))
B=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in B],p)
assert B.gcd(B.derivative()).is_one() and all(B(t)!=0 for t in (0,1))
split=lcm(*(f.degree() for f,m in B.factor()[1]))
assert split==4
F=fq_default_ctx(p,split,'w')
K=fq_default_poly_ctx(F)
Y=K.gen()
roots=[z for z,m in K([int(c) for c in B]).roots()]
assert len(roots)==7 and len(set(roots))==7
r=lambda n,d=1:F(n)/F(d)

def Us(a,b):
    return [r(1,5)*b-r(3,20)*a,
            r(1,6)*b*b+r(2,15)*a*b-r(1,5)*a*a,
            r(1,7)*b**3+r(5,42)*a*b*b+r(2,21)*a*a*b-r(3,14)*a**3]

def normalized_rows(Q,a,b):
    q=[Q[i] for i in range(5)]
    u=Us(a,b)
    return (q[0]-r(3,10)*a*a*q[2]-r(2,5)*a**3*q[3]-r(3,7)*a**4*q[4],
            q[1]+r(6,5)*a*q[2]+r(6,5)*a*a*q[3]+r(8,7)*a**3*q[4],
            sum((u[j]*q[j+2] for j in range(3)),F(0)))

def plane(a,b):
    H=[Y*Y-r(6,5)*a*Y+r(3,10)*a*a,
       Y**3-r(6,5)*a*a*Y+r(2,5)*a**3,
       Y**4-r(8,7)*a**3*Y+r(3,7)*a**4]
    U=Us(a,b)
    pivot=next(j for j in (0,1) if U[j]!=0)
    return [U[pivot]*H[j]-U[j]*H[pivot] for j in range(3) if j!=pivot]

counts=[0,0,0]
for a,b in permutations(roots,2):
    A,C=plane(a,b)
    for x,y in combinations([z for z in roots if z!=a and z!=b],2):
        assert A(x)*C(y)-A(y)*C(x)!=0
        counts[0]+=1

for b in roots:
    for ms in combinations([z for z in roots if z!=b],3):
        Q=K(1)
        for z in ms: Q*=Y-z
        A,C=[normalized_rows(q,b,b) for q in (Q,Y*Q)]
        assert A[0]*C[1]-A[1]*C[0]!=0
        counts[1]+=1
        A,C=[normalized_rows(q,Y,b) for q in (Q,Y*Q)]
        G=reduce(lambda u,v:u.gcd(v),
                 [A[i]*C[j]-A[j]*C[i] for i,j in combinations(range(3),2)])
        assert G.is_one()
        counts[2]+=1

assert counts==[420,140,140]
print('B splitting degree',split,'all three reducible-pencil gates',counts)
