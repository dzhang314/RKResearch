#!/usr/bin/env python3
import ast
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from math import comb

here=Path(__file__).resolve().parent
n="dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit"
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
rs=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
base=next(r/n for r in rs if (r/n/"SHA256SUMS").is_file()
          and sha256((r/n/"SHA256SUMS").read_bytes()).hexdigest()==pins[n])
prog=ast.parse((base/"gate.py").read_text())
assert isinstance(prog.body[-1],ast.For)
prog.body.pop()
exec(compile(prog,str(base/"gate.py"),"exec"))
assert tuple(sum((-1)**j*comb(k,j)*D[k] for k in range(j,7))
             for j in range(7))==D
for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if at(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*v) for v in hull(roots))==tuple(v%p for v in D)
    pair_values=[]
    row_values=[]
    for a,b in permutations(roots,2):
        ph=(b-2*a)*(2*b-a)
        assert red(ph)
        pair_values.append(red(ph))
        for z in roots+(0,1):
            if z in (a,b): continue
            num=a*b*(a+b)+(a*a-4*a*b+b*b)*z
            den=2*(a-2*b)*(2*a-b)
            assert red(num) and red(den)
            if direct:
                Da=Q(a**3,6)
                Db=Q(b**3*(b-2*a)*(z-a),6*(b-z)*(2*b-a))
                assert red(Db)
                X=(Q(b**3,6)-Db)/(a*(b-a))
                db=Q(b,2)-Q(a,b)*X
                H=Q(a,2)+Q(z-a,b-a)*(db+X*Da/Db-Q(a,2))
                actual=H-Da/(a*(a-b))-Db/(b*(b-a))
                assert actual==Q(num,den)
                dmod=red(actual)
            else:
                dmod=red(scale(num,den))
            assert dmod,(p,a,b,z)
            row_values.append((red(num),dmod))
    assert len(pair_values)==30 and len(row_values)==180
    print(p,"30 half/double guards and 180 fixed diagonals; products",
          prod(pair_values)%p,*(prod(v)%p for v in zip(*row_values)))
