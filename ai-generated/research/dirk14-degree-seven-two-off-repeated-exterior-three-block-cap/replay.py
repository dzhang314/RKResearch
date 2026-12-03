#!/usr/bin/env python3
"""Two localized axes: guarded degree-two clock and mixed quartic tests."""
import contextlib
from hashlib import sha256
import io
from itertools import permutations
from pathlib import Path
from runpy import run_path
import sympy as S

here=Path(__file__).resolve().parent.parent
pins={
    "dirk14-degree-seven-two-off-repeated-exterior-nonflat-one-zero-cap":
        "5b94bb56fbed51de191e690de5c4dd09861f0654119798967a7bc31c6acbbf50",
    "dirk14-degree-seven-two-off-repeated-exterior-mixed-cap":
        "e960b33459a4649916efbd5af69dd04db83d8077ff3ef5da750818fc19b47f6b",
}
for name,wanted in pins.items():
    path=here/name
    assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==wanted
    for line in (path/"SHA256SUMS").read_text().splitlines():
        sh,file=line.split("  ")
        assert sha256((path/file).read_bytes()).hexdigest()==sh

x=S.Symbol("X")
p=1237
R=[184,435,507,731,803,1054]
assert S.isprime(p) and len(set(R))==6 and 0 not in R and 1 not in R
J=S.Poly(S.jacobi(6,1,1,2*x-1),x,modulus=p).monic()
assert J==S.Poly(S.prod(x-r for r in R),x,modulus=p)
pairs=list(permutations([1]+R,2))
assert len(pairs)==42 and all((b-2*a)%p for a,b in pairs)
print("Every ordered pair of distinct proper clocks has live y-2x at the split place.")
path=here/"dirk14-degree-seven-two-off-repeated-exterior-mixed-cap"
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    run_path(str(path/"replay.py"))
assert buf.getvalue()==(path/"expected.txt").read_text()
print("Both nonzero local heights pay the pinned exact independent quartic determinant.")
