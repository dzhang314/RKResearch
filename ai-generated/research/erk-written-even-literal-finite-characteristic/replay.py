"""Exact split-prime check of the extra interior-mass norm."""
from math import comb, isqrt, prod

PRIMES = {6: 43, 7: 1237, 8: 1033, 9: 3529, 10: 523}


def evaluate(poly, x, p):
    out = 0
    for coefficient in reversed(poly):
        out = (x*out+coefficient) % p
    return out


def omit(poly, x, p):
    out = list(poly[1:])
    for j in range(len(out)-2, -1, -1):
        out[j] = (out[j]+x*out[j+1]) % p
    assert (poly[0]+x*out[0]) % p == 0
    return out


for q, p in PRIMES.items():
    assert p>2*q and all(p % d for d in range(2,isqrt(p)+1))
    unscaled = [k*(-1)**(q-k)*comb(q,k)*comb(q+k,k) for k in range(1,q+1)]
    assert unscaled[-1] % p
    roots = [x for x in range(p) if evaluate(unscaled,x,p)==0]
    assert len(roots)==q-1 and all(x not in (0,1) for x in roots)
    paid = []
    for x in roots:
        g = omit(unscaled,x,p)
        value = sum(a*b*(pow(i+j+2,-1,p)-pow(i+j+3,-1,p))
                    for i,a in enumerate(g) for j,b in enumerate(g)) % p
        paid.append(value)
    assert all(paid)
    print("q",q,"prime",p,"unscaled interior moments",*paid,"product",prod(paid)%p)
