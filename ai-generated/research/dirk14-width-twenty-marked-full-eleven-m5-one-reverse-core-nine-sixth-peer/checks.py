"""Exact primitive sixth read on all reflected Lobatto roles."""
from math import isqrt

D = (429, -1287, 1485, -825, 225, -27, 1)
PLACES = {
    202751: ((8122, 39185, 86172, 116580, 163567, 194630), 127057),
    202987: ((9318, 19286, 22445, 180543, 183702, 193670), 134672),
}
def value(a, x, p):
    y = 0
    for v in a:
        y = (y*x+v) % p
    return y

for p,(roots,expected) in PLACES.items():
    assert all(p % i for i in range(2,isqrt(p)+1)) and D[0] % p
    assert len(set(roots)) == 6 and all(0 < x < p and x != 1 and not value(D,x,p) for x in roots)
    product = 1
    for r in roots:
        a = [0,1]
        for t in roots:
            if t == r:
                continue
            b = [0]*(len(a)+1)
            for i,v in enumerate(a):
                b[i] -= t*v
                b[i+1] += v
            a = [v % p for v in b]
        out = sum(v*pow(r,i+1,p)*pow(i+1,-1,p) for i,v in enumerate(a)) % p
        assert out
        product = product*out % p
    assert product == expected
    print(p,'six primitive roles, product',product)
