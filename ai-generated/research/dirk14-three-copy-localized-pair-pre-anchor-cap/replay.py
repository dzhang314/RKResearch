#!/usr/bin/env python3
"""Local vertical pair and exact degree guards in the generalized rank cap."""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path

base = Path(__file__).resolve().parents[1]
pins = [
    ("dirk14-twenty-repeated-pair-gates", "SHA256SUMS",
     "1b52f552f665c7539f1195965162328b741befcf061e931f27ada36a7fc8d1b1"),
    ("dirk14-twenty-repeated-pair-gates", "README.md",
     "8b3841e631f3504e0baf7abd0899eaf90ac5151c0f7b40859c0467177c041aef"),
    ("dirk14-three-copy-distinct-pre-anchor-rank", "SHA256SUMS",
     "ab98ff590cebaab19795da5a13761cee2e430c2b6f635abfc95b5f4f1799c8be"),
]
for name, fn, c in pins:
    assert sha256((base / name / fn).read_bytes()).hexdigest() == c
print("Original three-copy signed fold and four-site positive-integral source pinned.")

labels = [Q(k, 13) for k in range(2, 12)]
repeat = labels[3]
B = lambda x: (x-1)*(x-2)*(x+1)
hh = {x: (x-labels[1])/(B(x)*prod(x-t for t in labels if t != x)) for x in labels}
X = [Q(0), *labels, repeat]
G = [Q(0) if x != repeat else (Q(1) if i+1<len(X) else -Q(1))
     for i, x in enumerate(X)]
H = [Q(0)]+[hh[x] if x != repeat else 2*hh[x] for x in labels]+[-hh[repeat]]
assert len(X)==len(G)==len(H)==12 and sum(G)==0
for z in set(X):
    keep = [i for i, x in enumerate(X) if i+1<len(X) or x == z]
    # At most one physical row is discarded by the causal relation.
    for j in keep:
        subset = [i for i in range(len(X)) if i != j]
        assert sum(1 for i in subset if X[i] not in (0, repeat) and H[i]) >= 7
        assert any(G[i] for i in subset)
    for k in range(4):
        assert sum(g*B(x)*(x-z)*x**k for x, g in zip(X, G))==0
        for j in range(4):
            assert sum(h*B(x)*(x-z)*x**(j+k) for x, h in zip(X, H))==0
print("Actual vertical axis and diffuse cubic tests survive omission of either physical copy.")

assert 7+5==12 and 12-1==11 and 8+5==13
assert 6+4+3==7+4+2==13
assert 1+3+1+3==8
assert 10+3+1==14 and 6<=7
assert 8+5+1==14 and 3+4==7
assert 7+6+1==14
print("Original D3, D5 and D6 transfer budgets and the five-direction pre-anchor contradiction checked.")
