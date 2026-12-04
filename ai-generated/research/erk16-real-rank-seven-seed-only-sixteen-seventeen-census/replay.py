"""The 147 actual penultimate right ports on the order-16 Lobatto grid."""
from fractions import Fraction as F
from itertools import combinations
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
    degree4 = [0, 0]
    for xs in combinations([0,*rr], 4):
        for b in rr:
            if b not in xs:
                assert I(xs,b), (p,xs,b)
                degree4[int(0 in xs)] += 1
    assert degree4 == [105, 140]
    repeat_origin = 0
    for xs in combinations(rr,5):
        assert I(xs,0), (p,xs,0)
        repeat_origin += 1
    assert repeat_origin == 21
    print(p, degree4, sum(degree4), repeat_origin, 'nonzero')

for p in (1033, 100483):
    verify(p)
