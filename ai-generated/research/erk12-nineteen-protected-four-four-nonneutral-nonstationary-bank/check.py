"""Ordinary fixed-root primitives and formal four-site feature identities."""
from pathlib import Path
import sys
from itertools import permutations

sys.path.insert(0, str(Path(__file__).resolve().parents[1] /
        "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K, J, monic, roots
from polynomial import P0, T

for ie, ia in permutations(range(5), 2):
    e, a = roots[ie], roots[ia]
    p = P0(monic(r for r in roots if r != e and r != a))
    v = J((p*T*(T-a)).c, e)
    assert v == J((p*T*T).c, e)-a*J((p*T).c, e) and v
    assert p(K(0)) and p(K(1)) and p(e) and p(a)
print("20/20 ordered fixed pairs: spare-forcing primitive nonzero; P(0), P(1), P(e), P(a) nonzero")
# Formal polynomials in the four amplitudes. No numerical Vandermonde test.
from collections import Counter
def add(*fs):
    z = Counter()
    for f in fs:
        z.update(f)
    return {m:v for m,v in z.items() if v}
def mul(a,b):
    z = Counter()
    for m,v in a.items():
        for n,w in b.items():
            z[tuple(x+y for x,y in zip(m,n))] += v*w
    return {m:v for m,v in z.items() if v}
def scale(f,k):
    return {m:k*v for m,v in f.items() if k*v}
one={(0,0,0,0):1}
x=[{tuple(int(j==i) for j in range(4)):1} for i in range(4)]
def powp(a,n):
    r=one
    for _ in range(n):
        r=mul(r,a)
    return r
for n in (3,4):
    det={}
    for perm in permutations(range(n)):
        v=one
        for i,j in enumerate(perm):
            v=mul(v,powp(x[i],j))
        inv=sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        det=add(det,scale(v,(-1)**inv))
    rhs=one
    for i in range(n):
        for j in range(i):
            rhs=mul(rhs,add(x[i],scale(x[j],-1)))
    assert det==rhs
print("four-site nonbinary carrier: size-three and size-four Vandermonde identities checked symbolically")
print("original occupied sites before forcing the spare: 4+10+3+1=18 of 19")
