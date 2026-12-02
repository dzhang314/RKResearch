#!/usr/bin/env python3
"""Fixed affine slope of the count-three high-mask determinant."""
import ast
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path

here = Path(__file__).resolve().parent
name = "dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins = dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
input_roots = tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
srcdir = next(r/name for r in input_roots if (r/name/"SHA256SUMS").is_file()
              and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest() == pins[name])
src = ast.parse((srcdir/"gate.py").read_text())
assert isinstance(src.body[-1], ast.For)
src.body.pop()
exec(compile(src, str(srcdir/"gate.py"), "exec"))

for p in (1237, 1361, 202751, 202987):
    assert p > 13 and 429 % p and all(p % a for a in range(2,isqrt(p)+1))
    roots = tuple(t for t in range(p) if at(D,t) % p == 0)
    assert len(roots) == 6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*a) for a in hull(roots)) == tuple(a % p for a in D)
    grid = (0,1)+roots
    beta = {t: primitive(cardinal(grid,t),1) for t in grid}
    values = []
    for rho in roots:
        r = tuple(t for t in roots if t != rho)
        P = hull(r)
        xp = (0,)+P
        yp = tuple(a-b for a,b in zip(P+(0,),xp))
        T = {t: primitive(xp,t) for t in r+(rho,)}
        S = {t: primitive(yp,1)-primitive(yp,t) for t in r}
        dp = tuple(j*P[j] for j in range(1,len(P)))
        f = interp(r,tuple(norm(-beta[t]*at(dp,t)*T[t]*S[t]) for t in r))
        assert all(red(T[t]) and red(at(f,t)) for t in r) and red(f[4]) and red(T[rho])
        y = {t: scale(T[t],at(f,t)) for t in r}
        Dv = tuple(at(interp((0,)+r,(0,)+tuple(norm(y[t]*t**j) for t in r)),rho)
                   for j in range(3))
        d0,d1,d2 = Dv
        for theta in r:
            fixed = tuple(t for t in r if t != theta)
            W = hull(fixed)
            assert red(W[0]) and red(at(W,theta)) and red(at(W,rho))
            O = interp(fixed,tuple(y[t] for t in fixed))
            q0 = scale(-O[0],W[0])
            qt = scale(y[theta]-at(O,theta),at(W,theta))
            if direct:
                # Assemble the literal polynomial determinant row-wise over Q.
                M = (tuple((z,) for z in Dv),
                     ((1,), (0,1), (0,0,1)),
                     ((q0, Q(qt-q0,theta)), (0,qt), (0,qt*theta)))
                c = [Q(0)]*4
                for u in permutations(range(3)):
                    sg = (-1)**sum(u[i]>u[j] for i in range(3) for j in range(i+1,3))
                    for i,v in enumerate(M[1][u[1]]):
                        for j,w in enumerate(M[2][u[2]]):
                            c[i+j] += sg * M[0][u[0]][0] * v*w
                slope = -theta*c[3]
                assert tuple(c) == (0, -rho*slope, Q((theta+rho)*slope,theta), Q(-slope,theta))
            else:
                # Expanded Vandermonde slope and known affine root.
                slope = norm(q0*d1+qt*(theta*d0-d1))
                intercept = norm(-q0*d2+qt*(-theta*d1+d2))
                assert norm(intercept+rho*slope) == 0
            row = tuple(map(red,(O[3],at(O,rho),slope)))
            assert all(row), (p,rho,theta,row)
            values.append(row)
    assert len(values) == 30
    print(p,"30 fixed pairs; cubic leading / pivot / determinant slope products",
          *(prod(z)%p for z in zip(*values)))
