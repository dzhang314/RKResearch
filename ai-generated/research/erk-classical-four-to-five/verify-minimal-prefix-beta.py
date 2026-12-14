"""Independent Fraction checks, no Lean, optimized rank, or numerical tolerances."""
from fractions import Fraction as Q
from itertools import permutations
from math import factorial as fac, prod

HNW = [[],[Q(1,2)],[Q(1,4),Q(1,4)],[Q(2,9),0,Q(1,9)],
       [Q(-5,18),Q(-5,36),0,Q(5,4)],[Q(27,5),2,-1,-9,Q(18,5)]]
CLASSICAL = [[],[Q(1,2)],[0,Q(1,2)],[0,0,1],
             [Q(9,64),0,Q(5,32),Q(-3,64)],
             [Q(63,625),Q(567,2500),Q(-77,625),Q(231,2500),Q(252,625)]]

def basis(rows):
    A=[v+[0]*(6-len(v)) for v in rows]
    vec=lambda z:[sum(a*b for a,b in zip(r,z,strict=True)) for r in A]
    one=[1]*6
    c=vec(one)
    c2=[x*x for x in c]
    c3=[x*x*x for x in c]
    d=vec(c)
    e=vec(c2)
    f=vec(d)
    Cd=[a*b for a,b in zip(c,d)]
    return [one,c,c2,c3,d,Cd,e,f],vec

def det(a):
    n=len(a)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
               *prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))

def lin(vs,coeffs):
    return [sum(x*y for x,y in zip(v,coeffs,strict=True)) for v in zip(*vs)]

M,vec=basis(HNW)
assert det(list(zip(*(M[i] for i in (0,1,2,3,4,6)))))== -Q(25,31104)
assert not any(lin(M,[0,-5,19,-18,2,0,-4,16]))
z=M[0]
for _ in range(5):
    z=vec(z)
assert z[-1]/60 == Q(1,960)

M,_=basis(CLASSICAL)
c=M[1]
P=[x*(x-Q(1,2))*(x-1) for x in c]
assert not any(lin([M[6],M[4],P],[1,-Q(1,2),Q(1,2)]))
assert det([tuple(M[j][i] for j in (0,1,2,3,4)) for i in (0,1,2,3,4)])!=0
assert not any(lin(M,[0,0,Q(1,4),-Q(1,2),-Q(1,2),1,0,0]))
assert all(not value for value in lin([M[7],M[5],M[4],P],[1,-1,Q(1,2),-Q(1,2)]))

G=[[Q(1,i+j+2) for j in range(3)] for i in range(3)]
assert det(G)==Q(1,43200) and det([r[:2] for r in G[:2]])==Q(1,72)
for k in range(10):
    moment=5*Q(1,fac(k+4))-2*Q(1,fac(k+3))+Q(1,4*fac(k+2))
    assert moment==Q(k*(k-1),4*fac(k+4))
print("Full HNW E3 determinant -25/31104; exact null polynomial -20 R.")
print("Classical example E3 rank 5; exact null polynomial R.")
print("Anchored Hilbert determinants 1/43200 and 1/72; Beta moments agree.")
