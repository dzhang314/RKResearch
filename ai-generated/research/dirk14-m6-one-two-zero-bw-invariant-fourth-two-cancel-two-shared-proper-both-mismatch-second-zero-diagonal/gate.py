#!/usr/bin/env python3
"""Five actual fixed proper marks of the two-over-one reverse quotient."""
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

for p in (1237, 1361, 202751, 202987):
    assert p > 13 and 429 % p and all(p % a for a in range(2,isqrt(p)+1))
    roots = tuple(t for t in range(p) if at(D,t) % p == 0)
    assert len(roots) == 6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*c) for c in hull(roots)) == tuple(c % p for c in D)
    rows = []
    for rho,tau in permutations(roots,2):
        P4 = tuple(t for t in roots if t not in (rho,tau))
        marks = tuple(t for t in roots if t != rho)
        four = hull(P4+(1,))
        five = hull(P4+(1,tau))
        H = {t: primitive(four,t)-primitive(four,1) for t in marks}
        J = {t: primitive(five,t)-primitive(five,1) for t in marks}
        M = tuple((H[t],t*H[t],t*t*H[t],J[t],t*J[t]) for t in marks)
        value = det(M)
        assert value, (p,rho,tau)
        rows.append(value)
    assert len(rows) == 30
    print(p, "30 ordered first/second cuts; five-mark determinant product",
          prod(rows)%p)
