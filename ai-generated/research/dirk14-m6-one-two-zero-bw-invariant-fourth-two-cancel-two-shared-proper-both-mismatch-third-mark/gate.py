#!/usr/bin/env python3
"""Actual reverse p3/p4 ratio gate at the fourth weighted proper debut."""
import ast
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path

here = Path(__file__).resolve().parent
source = "dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins = dict(s.split("\t") for s in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots_of_sources = tuple(Path(v) for v in environ.get(
    "RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
base = next(r/source for r in roots_of_sources if (r/source/"SHA256SUMS").is_file()
            and sha256((r/source/"SHA256SUMS").read_bytes()).hexdigest() == pins[source])
src = ast.parse((base/"gate.py").read_text())
assert isinstance(src.body[-1], ast.For)
src.body.pop()
exec(compile(src, str(base/"gate.py"), "exec"))

for p in (1237, 202751, 202987):
    assert p > 13 and 429 % p and all(p % a for a in range(2,isqrt(p)+1))
    roots = tuple(t for t in range(p) if at(D,t) % p == 0)
    assert len(roots) == 6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*c) for c in hull(roots)) == tuple(c % p for c in D)
    rows = []
    for rho,tau,v in permutations(roots,3):
        abc = tuple(t for t in roots if t not in (rho,tau,v))
        three = hull(abc+(1,))
        four = hull(abc+(1,v))
        H = {t: primitive(three,t)-primitive(three,1) for t in abc}
        J = {t: primitive(four,t)-primitive(four,1) for t in abc}
        assert all(red(H[t]) and red(J[t]) for t in abc)
        if direct:
            value = det(tuple((H[t],t*H[t],J[t]) for t in abc))
        else:
            vals = tuple(scale(J[t],H[t]) for t in abc)
            cr = interp(abc,vals)[2]
            value = red(cr*prod(H[t] for t in abc)*
                        prod(b-a for a,b in combinations(abc,2)))
        assert value, (p,rho,tau,v,abc)
        rows.append(value)
    assert len(rows) == 120
    print(p, "120 ordered first/second/third cuts; determinant product",
          prod(rows)%p)
