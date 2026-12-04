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
groups=[]
for d in range(6):
    l=m=0
    for selected in combinations(nodes[:-1],d):
        J=hull(selected)
        for a in (x for x in roots if x not in selected):
            I=left(J,1,a)
            assert I!=0, ('unmasked',selected,a)
            l+=1
            for xi in (x for x in nodes if x!=a and x not in selected):
                V=(left(J,2,a)-xi*I)%P
                assert V!=0, ('masked',selected,a,xi)
                m+=1
    groups.append((l,m))
assert groups==[(7,56),(49,343),(147,882),(245,1225),(245,980),(147,441)]
print("Unmasked and masked exact Lobatto checks by degrees 0..5:",groups)
count=0
for a in roots:
    J=hull(x for x in roots if x!=a)
    assert left(J,1,a)!=0, a
    count+=1
assert count==7
print("Live-origin sextic unmasked:",count)

right_count=[]
for d in range(7):
    count=0
    for selected in combinations(nodes[:-1],d):
        J=hull(selected)
        for b in (x for x in nodes[:-1] if x not in selected):
            assert right(J,0,b)!=0, ('reflected',selected,b)
            count+=1
    right_count.append(count)
assert right_count==[8,56,168,280,280,168,56]
print("Reflected fixed Lobatto checks by degrees 0..6:",right_count)
