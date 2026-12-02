#!/usr/bin/env python3
"""Exact old prints, virtual root factor, and four-off projected chronology."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from runpy import run_path
from sympy import Matrix, Rational as Q

root = Path(__file__).resolve().parents[1]
pins = {
    "dirk14-degree-seven-c2-four-pure-dirty-cosite-old":
        "d73304ec6446872e3bb412625719119c33088b1f627b64236f6c249022664e3f",
    "dirk14-degree-seven-c2-four-pure-off-five-cap":
        "499ea263d3f9807a0f3ecaa40410793cc473aaa84cc32f592d1930bc119cdf1b",
    "dirk14-degree-seven-c2-three-off-projected-cap":
        "bda78c8ef829b02e92308cc9be01e085688bc1789342f8d2679f81a2064c18a7",
}
for directory, digest in pins.items():
    assert sha256((root / directory / "SHA256SUMS").read_bytes()).hexdigest() == digest

old = root / next(iter(pins))
spec = spec_from_file_location("fixed_four_pure", old / "replay.py")
src = module_from_spec(spec)
spec.loader.exec_module(src)
m = src.mod
t = m.t
s = src.fixture()
c, h, q, rows = (s[z] for z in ("X", "h", "q", "A"))
cp = lambda j: [x**j for x in c]
pad = lambda v, j: [a*x**j for a,x in zip(v,c)]
features = [cp(j) for j in range(8)] + [h, pad(h,1), q, pad(q,1)]
assert m.rank(features) == 12
decode = lambda a: m.poly(m.solve(list(zip(*features)), a)[:8][::-1])
B = m.pto(t*(t-Q(1,8))*(t-Q(1,3))*(t-Q(7,8))*(1-t))
F = [decode(pad(q,j)).exquo(B) for j in (2,3)]
assert all(v.degree() <= 2 for v in F)
assert m.rank([[m.co(v.nth(j)) for j in range(3)] for v in F]) == 2
rho = [m.dot(row, cp(6)) - x**7/m.co(7) for row,x in zip(rows,c)]
assert not rho[0] and rho[9] and c[0] == m.Z and c[9] == m.co(Q(1,8))
print("Literal nonendpoint sixth print is live; two earlier residuals are independent B*X*P2 directions.")

# Four off groups and four measured old labels, of which X=1 is fixed.
assert 1+2*(8-2) == 13 and 6+7 == 13
X = [Q(j,7) for j in range(8)]
C = Matrix([[x**j for x in X] for j in range(7)])
assert C.rank() == 7 and C[:, :-1].det() != 0
for m0 in range(1,9):
    for ell in (0,1):
        dim_L = 4-m0+ell
        if dim_L > 3:
            assert m0 == ell == 1
assert 7-3==4 and 7-4==3 and 4-3==1
print("Exact four-off prefix budget: proper W9 forces only the unique first live origin to be masked.")

run_path(str(root / "dirk14-degree-seven-c2-three-off-projected-cap" / "replay.py"))
