#!/usr/bin/env python3
"""Fixed count-three cubic and affine numerator at a shared fitted pivot."""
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
    assert p > 13 and 429 % p and all(p % a for a in range(2, isqrt(p)+1))
    roots = tuple(t for t in range(p) if at(D,t) % p == 0)
    assert len(roots) == 6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*c) for c in hull(roots)) == tuple(c % p for c in D)
    grid = (0, 1) + roots
    beta = {t: primitive(cardinal(grid,t), 1) for t in grid}
    rows = []
    for rho in roots:
        pp = tuple(t for t in roots if t != rho)
        P = hull(pp)
        xp = (0,) + P
        yp = tuple(a-b for a,b in zip(P+(0,), xp))
        dp = tuple(j*P[j] for j in range(1, len(P)))
        T = {t: primitive(xp,t) for t in pp+(rho,)}
        S = {t: primitive(yp,1)-primitive(yp,t) for t in pp}
        Ft = {t: norm(-beta[t]*at(dp,t)*T[t]*S[t]) for t in pp}
        assert all(red(beta[t]) and red(T[t]) and red(Ft[t]) for t in pp) and red(T[rho])
        assert red(interp(pp, tuple(Ft[t] for t in pp))[4])
        for a in pp:
            rr = tuple(t for t in pp if t != a)
            o0 = interp(rr, tuple(scale(T[t],t*Ft[t]) for t in rr))
            o1 = interp(rr, tuple(scale(T[t],Ft[t]) for t in rr))
            q0, q1 = norm(at(o1,rho)), norm(-at(o0,rho))
            u = (q0,q1)
            o = tuple(norm(q0*v+q1*w) for v,w in zip(o0,o1))
            assert not norm(at(o,rho))
            sig = scale(a*Ft[a]*at(o,a), T[a])
            delta = norm(sig-at(u,a))
            entries = tuple(map(red, (q1, at(u,a), at(u,rho), o[3], at(o,a), delta)))
            assert all(entries), (p, rho, a, entries)
            rows.append(entries)
    assert len(rows) == 30
    print(p, "30 pairs: affine slope / u(a) / u(rho) / cubic leading / cubic(a) / amplitude-difference products",
          *(prod(z)%p for z in zip(*rows)))
