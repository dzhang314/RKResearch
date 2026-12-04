"""Exact split-prime witness for the rank-six quintic's singular Jacobi pencil."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import isqrt

P = 100483
roots = (20663, 31794, 41307, 50242, 59177, 68690, 79821)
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



nodes=(0,*roots,1)
totals=[]
for d in range(1,5):
    n=0
    for selected in combinations(nodes[:-1],d):
        J=hull(selected)
        for a in (x for x in roots if x not in selected):
            L=[left(J,j,a) for j in (1,2,3)]
            assert (L[0]*L[2]-L[1]**2)%P != 0, ('X anchor',d,selected,a)
            n+=1
    totals.append(n)
n=0
for selected in combinations(roots,3):
    J=hull((0,*selected))
    for a in (x for x in roots if x not in selected):
        L=[left(J,j,a) for j in (0,1,2)]
        assert (L[0]*L[2]-L[1]**2)%P != 0, ('J anchor',selected,a)
        n+=1
assert totals==[49,147,245,245] and n==140
print("Exact rank-nine quartic-trace determinants:",totals,n)
