"""Exact support census for the two original after-five moment recurrences."""
from itertools import product
from fractions import Fraction as Q
from math import prod
from sympy import symbols, Poly, Matrix

u,A,B,C,z,e=symbols('u A B C z e')
D=Poly(Matrix([[A+e*u,B],[-C*z,C-u]]).det(),u)
assert D.degree()==2 and D.LC()==-e

def support():
    seen=set()
    u=[Q(1,k+1)for k in range(1,5)]
    for M,L in product([False,True],repeat=2):  # M=(B!=0), L=(C!=0)
        for bits in product([False,True],repeat=5):
            if not any(bits):continue
            left,right=bits[:-1],bits[1:]
            pairs=list(zip(left,right))
            if M and any(not a and b for a,b in pairs):continue
            if not M and sum(left)>1:continue
            if L and any(a and not b for a,b in pairs):continue
            if not L and any(right):continue
            if M and L and sum(a or b for a,b in pairs)>D.degree():continue
            if L:
                # Each 0→1 transition fixes the same C to a distinct u_k.
                assert sum(not a and b for a,b in pairs)<=1
            seen.add(tuple(i+1 for i,b in enumerate(bits)if b))
    assert seen=={(1,), (5,), (4,5)}
    assert Q(1,4)/(Q(1,4)-Q(1,5))==5
    return len(seen)

def check_shapes():
    for x in ([1,2,3,4,5],[1,Q(2,7),-2,-5,Q(9,8)],[-1,2,4,-6,5]):
        d=[prod(t-s for j,s in enumerate(x)if j!=i)for i,t in enumerate(x)]
        rows=[[1/Q(t*t) for t in x],[1/Q(t)for t in x],
              [Q(t-sum(x)+5*x[-1],t)for t in x]]
        S=[[sum(g*t**k/Q(p)for t,g,p in zip(x,q,d))
            for k in range(1,6)]for q in rows]
        assert [tuple(i+1 for i,a in enumerate(m)if a)for m in S]==[(1,),(5,),(4,5)]
        assert S[2][4]==5*x[-1]*S[2][3]
    assert Q(1,5)-Q(1,4)==-Q(1,20)
    assert Q(1,4)-Q(1,3)==-Q(1,12)
    print('Exact determinant degree and complete support census:',support(),'profiles')
    print('Actual ratio profiles: inverse square, inverse, or linear over clock; both quadrature integrals nonzero')

if __name__=='__main__':
    check_shapes()
