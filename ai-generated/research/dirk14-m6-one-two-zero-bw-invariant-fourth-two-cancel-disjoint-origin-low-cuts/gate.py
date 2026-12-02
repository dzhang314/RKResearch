#!/usr/bin/env python3
"""Fixed two-scalar determinant retaining the affine terminal quotient factor."""
import ast
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path

here=Path(__file__).resolve().parent
name="dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
selected=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
d=next(r/name for r in selected if (r/name/"SHA256SUMS").is_file()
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
    grid=(0,1)+roots
    beta={t:primitive(cardinal(grid,t),1) for t in grid}
    vals=[]
    for rho in roots:
        r=tuple(t for t in roots if t!=rho)
        f=hull(r); xp=(0,)+f
        yp=tuple(a-b for a,b in zip(f+(0,),xp))
        T={t:primitive(xp,t) for t in r+(rho,)}
        S={t:primitive(yp,1)-primitive(yp,t) for t in r}
        df=tuple(j*f[j] for j in range(1,len(f)))
        F=interp(r,tuple(norm(-beta[t]*at(df,t)*T[t]*S[t]) for t in r))
        assert red(F[4]) and red(T[rho]) and all(red(at(F,t)) and red(T[t]) for t in r)
        v=tuple(scale(T[t],at(F,t)) for t in r)
        Y=interp(r,v)
        if direct:
            Z=interp(r,tuple(t*a for t,a in zip(r,v)))
        else:
            # Multiply Y by x modulo f, rather than interpolating again.
            Z=tuple(norm((Y[j-1] if j else 0)-Y[4]*f[j]) for j in range(5))
        value=det(((Y[0],Z[0]),(at(Y,rho),at(Z,rho))))
        assert value,(p,rho)
        vals.append(value)
    assert len(vals)==6
    print(p,"six true origin-canceled pivots; two-value affine-band determinant product",prod(vals)%p)
