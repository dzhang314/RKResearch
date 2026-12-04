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



from itertools import permutations
nodes=(0,*roots,1)

def det(A):
    n=len(A)
    s=0
    for perm in permutations(range(n)):
        coef=1
        for i in range(n):
            coef=coef*A[i][perm[i]]%P
        if sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))%2:
            s=(s-coef)%P
        else:s=(s+coef)%P
    return s

for v,h in ((2,5),(3,6),(2,6),(3,7)):
    d=h-v-2
    nr=d+1
    count=0
    for H0 in combinations(nodes[:-1],h-1):
        H=H0+(1,)
        J0=hull(r for r in nodes if r not in H)
        for b in H0:
            rows=[[right(J0,k+j,b) for j in range(nr)] for k in range(v)]
            if v>=nr:
                assert any(det([rows[i] for i in I]) for I in combinations(range(v),nr)), (v,H,b)
                count+=1
            else:
                assert (v,h,nr)==(2,6,3)
                for a in (r for r in H0 if r not in (0,b)):
                    test=rows+[[left(J0,k+j,a) for j in range(nr)] for k in (1,2)]
                    assert any(det([test[i] for i in I]) for I in combinations(range(4),nr)), (v,H,b,a)
                    count+=1
    assert count=={(2,5):280,(3,6):280,(2,6):980,(3,7):168}[v,h]
    print(f"v={v}, h={h}: rank {nr} in all {count} fixed Lobatto choices",flush=True)
