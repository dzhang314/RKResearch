#!/usr/bin/env python3
"""Generate only the two scale constants for the primitive-a square fixture."""
import ast
import hashlib
import math
from pathlib import Path
import re
import sys
from flint import fmpz_poly as Z

raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == "c46942bad653539cbddce811cdb915b872ce21a8c6f3008b0ba99724c246365c"
s = raw.decode()
P = Z(ast.literal_eval(re.search(r"^def P : ZP := (\[[^]]+\])",s,re.M)[1]))
a = re.search(r"^def aSeed : QP := fractions\s+(\d+)\s+(\[[^]]+\])",s,re.M)
da, aa = int(a[1]), Z(ast.literal_eval(a[2]))
dm = int(re.search(r"^def mSeed : QP := fractions\s+(\d+)",s,re.M)[1])
D = math.lcm(13,da,dm)
t = 2*(D//da)*aa-Z([0,D//13])
c = math.gcd(*(int(x) for x in t))
p = Z([int(x)//c for x in t])
q,r = divmod(p*p,P)
k = math.gcd(*(int(x) for x in r))
r0 = Z([int(x)//k for x in r])
assert t == c*p and p*p == P*q+k*r0 and P.degree() == 28 and P[28] == 1
norm = lambda p:sum(abs(int(x)) for x in p)
cost = norm(p)**2+k*norm(r0)+norm(P)*norm(q)
w, B = 1152, 1<<1152
assert c>0 and k>0 and cost.bit_length()==1077 and cost < B//2
def pack(p):
    z = 0
    for x in reversed(list(p)):
        z = z*B+int(x)
    return z
def unpack(z, n):
    cs = []
    for _ in range(n):
        next = (z+B//2)//B
        cs.append(z-B*next)
        z = next
    assert z==0
    return Z(cs)
n, m = pack(p)**2, pack(P)
g = (n+m//2)//m
assert unpack(g,27)==q and unpack(n-m*g,28)==k*r0
assert n-pack(k*r0)==m*pack(q)
print(f"""module

@[expose] public section

/-! Generated from the pinned SDIRK8 data. Do not track this file. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveASquare

def inputContent : Int := {c}
def localContent : Int := {k}

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveASquare
""",end="")
