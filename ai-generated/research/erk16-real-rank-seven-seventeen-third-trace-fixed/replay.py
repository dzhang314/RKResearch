"""Unit left ports for a fixed sextic at a literal seed origin."""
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
    # Here the true first living stage can be an early unit copy.
    count = 0
    for xs in combinations(rr,5):
        # K is X times the monic polynomial on those five proper roots.
        aa = [0,1]
        for x in xs:
            bb = [0]*(len(aa)+1)
            for j,y in enumerate(aa):
                bb[j] = (bb[j]-x*y) % p
                bb[j+1] = (bb[j+1]+y) % p
            aa = bb
        I0 = sum(y*pow(j+1,-1,p) for j,y in enumerate(aa)) % p
        assert I0, (p,xs)
        count += 1
    assert count == 21
    print(p, count, 'nonzero unit left ports')

for p in (1033, 100483):
    verify(p)
