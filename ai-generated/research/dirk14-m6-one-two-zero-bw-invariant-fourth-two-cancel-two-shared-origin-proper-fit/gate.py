#!/usr/bin/env python3
"""Literal zero and proper fitted early roots in the origin-canceled fourth-count quartic."""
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
    grid = (0,1)+roots
    beta = {t: primitive(cardinal(grid,t),1) for t in grid}
    for rho in roots:
        rr = tuple(t for t in roots if t != rho)
        P = hull(rr)
        dp = tuple(j*P[j] for j in range(1,len(P)))
        T = {t: primitive((0,)+P,t) for t in rr+(rho,)}
        P1 = hull(rr+(1,))
        S = {t: primitive(P1,t)-primitive(P1,1) for t in rr}
        Fe = {t: norm(-beta[t]*at(dp,t)*T[t]*S[t]) for t in rr}
        assert all(red(T[t]) and red(Fe[t]) for t in rr) and red(T[rho])
        F = interp(rr,tuple(Fe[t] for t in rr))
        assert red(F[4])
        H = {t: scale(T[t],Fe[t]) for t in rr}
        if direct:
            O0 = interp(rr,tuple(H[t] for t in rr))
            O1 = interp(rr,tuple(norm(t*H[t]) for t in rr))
            value = red(O0[0]*at(O1,rho)-O1[0]*at(O0,rho))
        else:
            W0 = {t: norm(at(cardinal(rr,t),0)*H[t]) for t in rr}
            Wr = {t: norm(at(cardinal(rr,t),rho)*H[t]) for t in rr}
            value = red(sum((b-a)*W0[a]*Wr[b] for a in rr for b in rr))
        assert value, (p,rho)
        rows.append(value)
    assert len(rows) == 6
    print(p, "six fixed own pivots; two-literal-root determinant product",prod(rows)%p)
