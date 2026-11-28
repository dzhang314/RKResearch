from fractions import Fraction as Q
from math import gcd
# Completeness input: the von Känel–Matschke published count, matched exactly.
SMALL=(2,3,5,7,11)
CENSUS_SIZE=190
def strip(n):
    n = abs(n)
    assert n
    for p in SMALL:
        while n % p == 0:
            n //= p
    return n

def paid(x):
    return strip(x.denominator) == 1

def unit(x):
    return x != 0 and paid(x) and strip(x.numerator) == 1

def s_numbers(bound):
    v = {1}
    for p in SMALL:
        R = set(v)
        for x in v:
            while x * p <= bound:
                x *= p
                R.add(x)
        v = R
    return sorted(v)

def signed_census():
    base = s_numbers(18225)
    member = set(base)
    triples = [(a,b,a+b) for j,a in enumerate(base) for b in base[j:]
               if a+b in member and gcd(a,b) == 1]
    assert len(triples) == CENSUS_SIZE and max(c for _,_,c in triples) == 18225
    # The independently obtained count equals the published complete count.
    out = {x for a,b,c in triples for x in
           (Q(a,c),Q(b,c),Q(c,a),Q(c,b),Q(-a,b),Q(-b,a))}
    assert len(out) == 1137 and all(unit(x) and unit(1-x) for x in out)
    return out
