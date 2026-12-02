#!/usr/bin/env python3
"""Third inverse proper debut: exact p2/p3 own-mark determinant."""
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
    for psi in roots:
        for pair in combinations(tuple(t for t in roots if t != psi),2):
            marks = tuple(sorted((psi,)+pair))
            two = hull(pair+(1,))
            three = hull(pair+(1,psi))
            H = {t: primitive(two,t)-primitive(two,1) for t in marks}
            J = {t: primitive(three,t)-primitive(three,1) for t in marks}
            assert all(red(H[t]) for t in pair)
            M = tuple((H[t],t*H[t],J[t]) for t in marks)
            value = det(M)
            assert value, (p,psi,pair)
            rows.append(value)
    assert len(rows) == 60
    print(p, "60 own-mark/preceding-pair cases; determinant product",
          prod(rows)%p)
