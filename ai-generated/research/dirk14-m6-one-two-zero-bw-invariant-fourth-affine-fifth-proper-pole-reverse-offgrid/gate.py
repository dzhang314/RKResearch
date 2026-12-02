#!/usr/bin/env python3
"""Symbolic compensator coefficients in a free clock, via exact interpolation."""
import ast
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path

here=Path(__file__).resolve().parent
name="dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
d=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
       and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
program=ast.parse((d/"gate.py").read_text())
assert isinstance(program.body[-1],ast.For)
program.body.pop()
exec(compile(program,str(d/"gate.py"),"exec"))

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%a for a in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if at(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*a) for a in hull(roots))==tuple(a%p for a in D)
    checks=0
    for rho in roots:
        R=tuple(t for t in roots if t!=rho)
        P=hull(R)
        dp=tuple(j*P[j] for j in range(1,len(P)))
        for pick in combinations(R,3):
            L={t:cardinal(pick,t) for t in pick}
            if direct:
                # Rebuild three bivariate coefficient slices by exact
                # Vandermonde on the five actual fixed P sites.
                coeff=tuple(interp(R,tuple(at(dp,t)*L[t][j] if t in L else 0
                                           for t in R)) for j in range(3))
                top=tuple(tuple(coeff[j][k] for j in range(3)) for k in (4,3,2))
            else:
                # Sum the exact quotient P/(x-t) times the parameter cardinals.
                stack={t:hull(tuple(x for x in R if x!=t)) for t in pick}
                top=tuple(tuple(norm(sum(stack[t][k]*L[t][j] for t in pick))
                                for j in range(3)) for k in (4,3,2))
            assert top == ((1,0,0),(P[4],1,0),(P[3],P[4],1)), (p,rho,pick)
            checks+=1
    assert checks==60
    print(p,checks,"three-root polarized compensation profiles; coefficients exact")
