"""The 147 actual penultimate right ports on the order-16 Lobatto grid."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, isqrt

p7 = [F(-1, 1430), F(7, 286), F(-7, 26), F(35, 26),
      F(-7, 2), F(49, 10), F(-7, 2), F(1)]

L8 = [(-1)**k * comb(8,k) * comb(8+k,k) for k in range(9)]
assert p7 == [F((k+1)*L8[k+1], 8*L8[8]) for k in range(8)]

def verify(p):
    assert all(p % d for d in range(2, isqrt(p) + 1))
    def coeff(v):
        return v.numerator * pow(v.denominator, -1, p) % p
    def ev(P, x):
        z = 0
        for a in P[::-1]:
            z = (z*x+a) % p
        return z
    rr = [x for x in range(p) if ev(list(map(coeff, p7)), x) == 0]
    assert len(rr) == 7 and 0 not in rr and 1 not in rr
    def I(xs, b):
        # J is the monic polynomial on xs. Integrate (1-X)*J from b to 1.
        aa = [1]
        for x in (*xs, 1):
            bb = [0]*(len(aa)+1)
            for j, y in enumerate(aa):
                bb[j] = (bb[j]-x*y) % p
                bb[j+1] = (bb[j+1]+y) % p
            aa = bb
        return -sum(y*(1-pow(b,j+1,p))*pow(j+1,-1,p)
                    for j,y in enumerate(aa)) % p
    def det(rows):
        a,b,c=rows
        return sum(a[k]*(b[(k+1)%3]*c[(k+2)%3]-b[(k+2)%3]*c[(k+1)%3]) for k in range(3))%p
    counts=[0,0]
    for v,w in combinations([0,*rr],2):
        P=[v*w,-(v+w),1]
        for a,b in permutations([r for r in rr if r not in (v,w)],2):
            L=lambda j,k:sum(y*pow(a,i+j+k+1,p)*pow(i+j+k+1,-1,p)
                               for i,y in enumerate(P))%p
            R=lambda j,k:sum(y*((1-pow(b,i+j+k+1,p))*pow(i+j+k+1,-1,p)
                                  -(1-pow(b,i+j+k+2,p))*pow(i+j+k+2,-1,p))
                               for i,y in enumerate(P))%p
            rows=[[F(j,k) for k in range(3)] for F,j in [(L,1),(L,2),(R,0),(R,1)]]
            assert any(det(rows_) for rows_ in combinations(rows,3)), (p,v,w,a,b)
            counts[int(v==0)]+=1
    assert counts==[420,210]
    print(p,counts,'full rank')

for p in (1033, 100483):
    verify(p)
