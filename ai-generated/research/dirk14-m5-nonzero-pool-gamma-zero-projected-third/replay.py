#!/usr/bin/env python3
"""Arbitrary-head divided difference and pinned actual four-row affine gate."""
from itertools import permutations
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from runpy import run_path
from math import prod,isqrt
from algebra import lin,conv,integer_J
try:
    from flint import nmod_poly
except ImportError:
    nmod_poly=None
D=[1,-27,225,-825,1485,-1287,429]
EXPECT={1237:657,202751:14484,202987:162712}
root=Path(__file__).resolve().parent
NAME="dirk14-m5-zero-pool-grid-escape-early-theta-exclusion"
rows=dict(l.split("\t") for l in (root/"PINNED.tsv").read_text().splitlines()[1:])
bases=tuple(Path(x).resolve() for x in environ.get("RK_M5_INPUT_ROOTS",str(root.parent)).split(pathsep))
source=next(base/NAME for base in bases if (base/NAME/"SHA256SUMS").is_file()
            and sha256((base/NAME/"SHA256SUMS").read_bytes()).hexdigest()==rows[NAME])
old=run_path(str(source/"replay.py"))
for p,target in EXPECT.items():
    assert p>429 and all(p%i for i in range(2,isqrt(p)+1))
    roots=[r for r in range(p) if not lin(D,r)%p]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    inv=lambda a:pow(a%p,-1,p)
    v=1;n=0
    for xs in permutations(roots,3):
        q=[0,1]
        for y in xs:q=conv(q,[-y,1])
        J=[integer_J(q,y)%p for y in xs]
        Jp=[integer_J([0]+q,y)%p for y in xs]
        assert all(J)
        dd=sum(b*inv(a*prod(x-y for y in xs if x!=y))
                  for x,a,b in zip(xs,J,Jp))%p
        assert dd,(p,xs)
        if nmod_poly is not None:
            F=nmod_poly(q,p)
            I=F.integral();IF=(F*nmod_poly([0,1],p)).integral()
            xdd=sum(IF(x)/I(x)*inv(prod(x-y for y in xs if x!=y)) for x in xs)
            assert int(xdd)==dd
        v=v*dd%p;n+=1
    assert n==120 and v==target
    print(f"{p}: all {n} ordered triples; fixed arbitrary-head divided difference product {v}.")
for p,want in {202751:74091,202987:67193}.items():
    roots=old['b'].fixed_roots(p)[0];z=1;n=0
    for xs in permutations(roots,4):
        B,R=old['profile'](xs,xs[2],1,p)
        f=old['head_fit'](xs,B,R,lambda y:1,p)
        g=old['head_fit'](xs,B,R,lambda y:y,p)
        d=old['sylvester44'](f,g,p)
        assert d
        z=z*d%p;n+=1
    assert n==360 and z==want
    print(f"{p}: {n} ordered first-four tuples; pinned true quadratic head resultant product {z}.")
