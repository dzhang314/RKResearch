#!/usr/bin/env python3
"""Verify the entire integer prime-support cutoff for the three quotients."""
from hashlib import sha256
from math import gcd, prod, isqrt
from pathlib import Path
from runpy import run_path
import sys

from flint import fmpz_poly

sys.set_int_max_str_digits(0)
base=run_path(str(Path(__file__).with_name("filter.py")))
P=base["quotients"]()
strip=base["strip_pay"]
for i,p in enumerate(P):
    c=gcd(*p)
    paid=c//strip(c)
    P[i]=fmpz_poly([a//paid for a in p])
    print("quotient",i,"paid content removed bits",paid.bit_length(),flush=True)

G=0
for i in (1,2):
    raw=abs(int(P[0].resultant(P[i])))
    assert raw
    G=gcd(G,strip(raw))
    print("exact quotient resultant pair 0",i,"unpaid gcd digits",len(str(G)),
          "SHA256",sha256(str(G).encode("ascii")).hexdigest(),flush=True)
PRIMES=(151969,90388477266463,622290605501492615306086577)
assert G==8547937152865080711406780497457202589933370319==prod(PRIMES)
# Recursive Lucas certificates. The factorization of each value minus one is
# complete. A unit test at every prime factor supplies the full order in
# the multiplicative group modulo each putative prime divisor.
NODES={
    151969:(7,{2:5,3:1,1583:1}),
    90388477266463:(3,{2:1,3:2,23:1,218329655233:1}),
    622290605501492615306086577:(3,{2:4,648481:1,59975793961339327531:1}),
    218329655233:(10,{2:6,3:1,13:1,17:1,229:1,22469:1}),
    59975793961339327531:(2,{2:1,3:1,5:1,773:1,97580999:1,26503913:1}),
}
def verify(p):
    if p not in NODES:
        assert 2<=p<10**8 and all(p%d!=0 for d in range(2,isqrt(p)+1))
        return
    w, factors=NODES[p]
    assert prod(q**e for q,e in factors.items())==p-1
    for q in factors:
        verify(q)
        assert gcd(pow(w,(p-1)//q,p)-1,p)==1
    assert pow(w,p-1,p)==1

for p in PRIMES:
    verify(p)
print("exact unpaid gcd and certified prime factors",G,*PRIMES)
print("OK: outside these three paid characteristics both parameters must lie on the degree-seven hull")
