"""Undivided origin read and first different proper precision-two tap."""
from hashlib import sha256
from pathlib import Path
from sympy import Poly, cancel, symbols
r=Path(__file__).resolve().parents[1]
for name,h in (
    ("dirk14-eight-old-restored-forced-origin", "d056d26f482a560d706f5036965aa77275ee20ecb5968bf7f1e98c659e1a0e5c"),
    ("dirk14-eight-old-vertical-d2-two-support-cap", "799e737a87f49389cd364d4216e60244a9d6ecbba5d8aa36c19d5923ac6ae34b"),
):
    assert sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==h
X,p,u=symbols("X p u")
L=X*(X-u)/(p*(p-u))
l=Poly(L,X).integrate().eval(u)
assert cancel(l-u**3/(6*p*(u-p)))==0
assert p*p*(p/2)-p**3/3==p**3/6
assert cancel(l*p**3/6-u**3*p**2/(36*(u-p)))==0
print("Exact origin/proper physical histories and the nonzero first pure exterior mark.")
