#!/usr/bin/env python3
"""Exact shifted Legendre orthogonality, root brackets, and 90 pair determinants."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

import sympy as s

X = s.Symbol("X")
L5 = (252,-630,560,-210,30,-1)
L6 = (924,-2772,3150,-1680,420,-42,1)
D = 10**12
FLOORS = (33765242898,169395306766,380690406958,
          619309593041,830604693233,966234757101)
ROOTS = tuple((Q(a,D),Q(a+1,D)) for a in FLOORS)


def rational_eval(coeff,x):
    q=Q(0)
    for v in coeff:
        q=q*x+v
    return q


def orthogonal(coeff, through):
    n=len(coeff)-1
    return all(sum((Q(a,n-j+k+1) for j,a in enumerate(coeff)), Q(0)) == 0
               for k in range(through+1))


def point(q):
    return Q(q),Q(q)


def plus(a,b):
    return a[0]+b[0],a[1]+b[1]


def minus(a,b):
    return a[0]-b[1],a[1]-b[0]


def mul(a,b):
    h=tuple(u*v for u in a for v in b)
    return min(h),max(h)


def coeffs(i,j):
    a,b=ROOTS[i],ROOTS[j]
    return (mul(a,b),minus(point(0),plus(a,b)),point(1))


def moment(k, ab, target):
    x=ROOTS[target]
    v=point(0)
    for j,c in reversed(tuple(enumerate(ab))):
        v=plus(mul(x,v),mul(point(Q(1,k+j+1)),c))
    for _ in range(k+1):
        v=mul(x,v)
    return v


def main():
    assert orthogonal(L5,4) and orthogonal(L6,5)
    A=s.Poly.from_list(L5,X,domain=s.QQ)
    B=s.Poly.from_list(L6,X,domain=s.QQ)
    assert A.gcd(B)==s.Poly(1,X,domain=s.QQ)
    for i,(a,b) in enumerate(ROOTS):
        assert 0<a<b<1
        assert rational_eval(L6,a)*rational_eval(L6,b)<0
        if i:
            assert ROOTS[i-1][1]<a
    print("exact shifted Legendre L5/L6 orthogonality and gcd 1; six brackets")
    counts=Counter()
    for i,j in combinations(range(6),2):
        ab=coeffs(i,j)
        for x in range(6):
            m1,m2,m3=(moment(k,ab,x) for k in (1,2,3))
            lo,hi=minus(mul(m1,m3),mul(m2,m2))
            if lo>0:
                sign,gap=1,lo
            else:
                assert hi<0
                sign,gap=-1,-hi
            assert gap>Q(1,10**17)
            counts[x in (i,j),sign]+=1
    assert counts=={(True,1):25,(True,-1):5,(False,1):46,(False,-1):14}
    print("target in pair: 25 positive, 5 negative")
    print("target outside pair: 46 positive, 14 negative")
    print("all 90 determinant absolute lower bounds exceed 1e-17 exactly")


if __name__=="__main__":
    main()
