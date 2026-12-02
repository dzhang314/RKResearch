#!/usr/bin/env python3
"""New degree-six affine quotient and high seven-cut five-site determinant."""
import ast
from hashlib import sha256
from math import comb
from os import environ, pathsep
from pathlib import Path

here = Path(__file__).resolve().parent
name = "dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins = dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
selected = tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
d = next(r/name for r in selected if (r/name/"SHA256SUMS").is_file()
         and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest() == pins[name])
program = ast.parse((d/"gate.py").read_text())
assert isinstance(program.body[-1],ast.For)
program.body.pop()
exec(compile(program,str(d/"gate.py"),"exec"))

def leg(n):
    return tuple((-1)**(n-j)*comb(n,j)*comb(n+j,j) for j in range(n+1))
H = tuple(a+b for a,b in zip(leg(6)+(0,),leg(7)))

for p in (1237,1361,202751,202987):
    assert p > 13 and 429 % p and all(p % a for a in range(2,isqrt(p)+1))
    grid0 = tuple(t for t in range(p) if at(D,t)%p == 0)
    assert len(grid0)==6 and 0 not in grid0 and 1 not in grid0
    assert tuple(red(429*a) for a in hull(grid0))==tuple(a%p for a in D)
    grid=(0,1)+grid0
    beta={t:primitive(cardinal(grid,t),1) for t in grid}
    vals=[]
    for rho in grid0:
        r=tuple(t for t in grid0 if t!=rho)
        P=hull(r); xp=(0,)+P
        yp=tuple(a-b for a,b in zip(P+(0,),xp))
        T={t:primitive(xp,t) for t in r+(rho,)}
        S={t:primitive(yp,1)-primitive(yp,t) for t in r}
        Dp=tuple(j*P[j] for j in range(1,len(P)))
        F=interp(r,tuple(norm(-beta[t]*at(Dp,t)*T[t]*S[t]) for t in r))
        assert red(F[4]) and red(T[rho]) and all(red(at(F,t)) and red(T[t]) for t in r)
        B={}
        for t in r:
            if direct:
                # Synthetic coefficients in x, then Horner read at x=t;
                # use the same parameter eta as in the affine divisor.
                b=[(Q(0),)*4 for _ in range(4)]
                b[3]=(F[4],0,0,0)
                for j in range(2,-1,-1):
                    b[j]=(F[j+1],)+b[j+1][:3]
                B[t]=tuple(sum(b[k][j]*t**k for k in range(4)) for j in range(4))
            else:
                B[t]=tuple(norm(sum(F[k]*t**(k-1-j) for k in range(j+1,5)))
                           for j in range(4))
        P0=tuple(interp((0,rho)+r,(0,0)+tuple(scale(T[t]*B[t][j],at(F,t)) for t in r))
                 for j in range(4))
        fit={t:mul((t,-1),tuple(scale(primitive(g,t),T[t]) for g in P0)) for t in r}
        qnorms=[]
        for k in range(2,5):
            g=tuple(interp(r,tuple(fit[t][j] for t in r))[k] for j in range(5))
            qnorms.append(quotient_norm(F,g))
        read=tuple(scale(at(H,t),T[t]) for t in r)
        U=interp(r,read)
        if direct:
            X=interp(r,tuple(t*a for t,a in zip(r,read)))
            det7=det(((U[4],X[4]),(U[3],X[3])))
        else:
            det7=red(U[4]*(U[2]-P[3]*U[4])-U[3]*(U[3]-P[4]*U[4]))
        row=tuple(qnorms)+(det7,)
        assert all(row),(p,rho,row)
        vals.append(row)
    assert len(vals)==6
    print(p,"six fixed pivots; three affine-fit norms / five-sample high determinant",
          *(prod(col)%p for col in zip(*vals)))
