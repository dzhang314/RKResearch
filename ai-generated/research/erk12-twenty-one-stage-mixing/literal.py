"""Read exact 21/12 source literals, checking immutable upstream bytes."""
from functools import cache
from hashlib import sha256
from math import isqrt
import gzip
import json
import sys

LITERAL_SHA = "69b89f8861c4f57bbd8ebeb6d7d8746247e6d981006801f894a7cb8564759a18"
TRACE_SHA = "29af679239def6849b8d7cd520987fc853464d44ec7df67fb0f451b7c6366cf7"
PFX = "52393576689567345477809458474543221614514244939614654251976445165271358770602000"
PLACES = [(137, 36, 6), (137, 36, -6), (139, 40, 57), (139, 40, -57)]
N = 21

def load(path, digest=LITERAL_SHA):
    sys.set_int_max_str_digits(0)
    raw = gzip.decompress(path.read_bytes())
    assert sha256(raw).hexdigest() == digest
    return json.loads(raw)

def split(data, p, v, s):
    @cache
    def rat(a):
        u = a.split("/")
        return (int(u[0]) if len(u) == 1 else int(u[0])*pow(int(u[1]),-1,p)) % p
    @cache
    def evaluate(coef):
        z = 0
        for a in reversed(coef):
            z = (v*z+rat(a)) % p
        return z
    assert all(p % i for i in range(2, isqrt(p)+1))
    assert evaluate(tuple(data["vpoly"])) == 0
    assert sum(i*rat(a)*pow(v,i-1,p) for i,a in enumerate(data["vpoly"]) if i) % p
    assert evaluate(tuple(data["s2"])) == s*s % p
    def at(u):
        return (evaluate(tuple(u[0]))+s*evaluate(tuple(u[1]))) % p
    return at

def certify_base(data):
    from flint import fmpq, fmpq_poly
    P = fmpq_poly(list(map(fmpq,data["vpoly"])))
    assert P.degree() == 28 and P[28] == 1
    unit, factors = P.factor()
    assert len(factors) == 1 and factors[0][1] == 1 and unit*factors[0][0] == P

def oriented(data):
    from flint import arb, ctx, fmpq as Q
    ctx.prec = 1200
    def horner(c, z):
        u = arb(0)
        for a in reversed(c):
            u = u*z+arb(Q(a))
        return u
    a = Q(PFX) / 10**len(PFX)
    b = a + Q(1,10**len(PFX))
    v = arb((a+b)/2,(b-a)/2)
    coef = data["vpoly"]
    assert v.contains(a) and v.contains(b)
    assert horner(coef,arb(a))*horner(coef,arb(b)) < 0
    assert not horner([str(i*Q(x)) for i,x in enumerate(coef)][1:],v).contains(0)
    s2 = horner(data["s2"],v)
    assert s2 > 0
    s = s2.sqrt()
    t = horner(data["t"],v)
    assert 0 < s < v < t < 1
    def at(u):
        return horner(u[0],v)+s*horner(u[1],v)
    return at, v, s, t
