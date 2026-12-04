"""Exact split-prime witness for the rank-six quintic's singular Jacobi pencil."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import isqrt

P = 1033
roots = (207, 235, 353, 517, 681, 799, 827)
p7 = [Q(-1,1430),Q(7,286),Q(-7,26),Q(35,26),Q(-7,2),Q(49,10),Q(-7,2),Q(1)]
assert all(P % i for i in range(2,isqrt(P)+1))
assert len(set(roots)) == 7
assert all(sum(v*Q(1,(j+k+2)*(j+k+3)) for j,v in enumerate(p7)) == 0
           for k in range(7))
assert all(sum(v.numerator*pow(v.denominator,-1,P)*pow(a,j,P) for j,v in enumerate(p7)) % P == 0
           for a in roots)

def hull(indices):
    a=[1]
    for r in indices:
        b=[(-r*a[0])%P]
        b.extend((a[j-1]-r*a[j])%P for j in range(1,len(a)))
        b.append(a[-1])
        a=b
    return a

def primitive(f,k,a,b):
    return sum(v*(pow(b,j+k+1,P)-pow(a,j+k+1,P))*pow(j+k+1,-1,P)
               for j,v in enumerate(f))%P

def left(f,k,a):
    return primitive(f,k,0,a)

def right(f,k,b):
    return (primitive(f,k,b,1)-primitive(f,k+1,b,1))%P

totals=[]
for d,jr in ((5,0),(4,1)):
    left_count=right_count=0
    for fixed in combinations(roots,d):
        f=hull(fixed)
        for a in (r for r in roots if r not in fixed):
            assert left(f,1,a) != 0, ('left',d,fixed,a)
            assert right(f,jr,a) != 0, ('right',d,fixed,a)
            left_count+=1
            right_count+=1
    totals.extend((left_count,right_count))

count=0
for a,c,b in permutations(roots,3):
    f=hull(r for r in roots if r not in (a,c,b))
    assert (left(f,2,a)*right(f,0,b)-left(f,1,a)*right(f,1,b)) % P != 0, ('unanchored moving',a,c,b)
    count+=1
totals.append(count)

count=0
for fixed in combinations(roots,3):
    f=hull(fixed)
    for a in (r for r in roots if r not in fixed):
        assert (left(f,2,a)**2-left(f,1,a)*left(f,3,a)) % P != 0, ('anchored moving',fixed,a)
        count+=1
totals.append(count)

assert totals == [42,42,105,105,210,140]
print('P7 split-prime exact checks:', totals)
