#!/usr/bin/env python3
"""Paid Jacobi model, then one-primitive geometric replays at 103 and 1033."""
from itertools import permutations
from math import isqrt, lcm
from flint import fmpq, fmpq_poly, fmpq_mat, nmod_poly, fq_default_ctx, fq_default_poly_ctx

paid=(2,3,5,7,11,13)
F=fmpq
X=fmpq_poly([0,1])
N=(2*X-1)*fmpq_poly([1,-33,319,-1287,2431,-2145,715])
D=N/1430
assert D.degree()==7 and D[7]==1
for i in range(7):
    assert ((X*(1-X)*D*X**i).integral())(1)==0
def strip(n):
    n=abs(int(n))
    for p in paid:
        while n and n%p==0:
            n//=p
    return n
G=fmpq_mat([[F(1,(i+j+2)*(i+j+3)) for j in range(7)] for i in range(7)])
det=G.det()
assert strip(det.numer())==strip(det.denom())==1
print('paid Jacobi Gram 7 and seven exact moments PASS')

for p in (103,1033):
    assert all(p%d for d in range(2,isqrt(p)+1))
    Dp=nmod_poly([int(x)%p for x in N],p)
    _,factors=Dp.factor()
    degrees=sorted(f.degree() for f,e in factors)
    assert all(e==1 for f,e in factors)
    k=lcm(*degrees)
    assert (p,k) in ((103,4),(1033,1))
    Fld=fq_default_ctx(p,k,'w')
    C=fq_default_poly_ctx(Fld)
    Dk=C([int(x) for x in Dp])
    Xk=C.gen()
    roots=[a for a,e in Dk.roots() if e==1]
    assert len(roots)==7 and all(x!=0 and x!=1 for x in roots)
    counts=[]
    for n in (2,3):
        count=0
        for seq in permutations(roots,n):
            hull=C([1])
            for x in seq:
                hull*=Xk-x
            Q,R=divmod(Dk,hull)
            assert R==0
            if n==3:
                Q*=Xk-1
            a=seq[0]
            I=sum(Q[i]*a**(i+2)*Fld(pow(i+2,-1,p))
                  for i in range(Q.degree()+1))
            assert I!=0
            count+=1
        counts.append(count)
    assert counts==[42,210]
    print(p,'factor degrees',degrees,'split degree',k,
          'two/three-root nonzero primitives',counts)
