#!/usr/bin/env python3
"""No unknown ratio is reduced: two fixed cubics on all proper clock triples."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-three-proper-two-exterior-ingress'))
src=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
C=ModuleType('paid_both_exteriors_cubic'); C.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),C.__dict__)

def interp(f,p):
    vals=list(f)
    ans=[0]*len(vals)
    base=(1,)
    for i in range(len(f)):
        d=vals[0]*pow(prod(range(1,i+1)),-1,p)
        for j,x in enumerate(base):ans[j]=(ans[j]+d*x)%p
        vals=[(y-x)%p for x,y in zip(vals,vals[1:])]
        base=C.mul(base,(-i,1),p)
    assert ans[-1]
    return tuple(ans)

for p in (202751,202987):
    if direct:
        nodes=tuple(x for x in range(p) if C.mod_at(C.D,x,p)==0)
        def data(a,b,c):
            z=C.stdlib_cubic(a,b,c,p)
            def reads(X):
                q=(0,1)
                for t in (X,a,b):q=C.mul(q,(-t,1),p)
                v=C.mul(q,(-c,1),p)
                def I(f,t):
                    return C.mod_at((0,)+tuple(x*pow(i+1,-1,p)%p for i,x in enumerate(f)),t,p)
                return I(q,a),I(q,b),(b-X)*I(q,b)*I(v,a)-(a-X)*I(q,a)*I(v,b)
            rows=tuple(reads(t) for t in (0,1,2,3))
            c0,c1,e=zip(*rows)
            return z,interp(e,p),(interp(c0[:2],p),interp(c1[:2],p))
        def res(f,g):return C.stdlib_res(f,g,p)
    else:
        from flint import fmpz_mod_poly_ctx
        R=fmpz_mod_poly_ctx(p); X=R.gen()
        u,fs=R(list(C.D)).factor()
        assert int(u)==429 and len(fs)==6 and all(f.degree()==m==1 for f,m in fs)
        nodes=tuple(sorted(int(-g[0]/g[1]) for g,m in fs))
        def data(a,b,c):
            w=(0,-a*b*c,a*b+a*c+b*c,-a-b-c,1)
            v=(0,a*b,-a-b,1)
            def I(f,t,k):
                return sum(x*t**(i+k+1)*pow(i+k+1,-1,p) for i,x in enumerate(f))%p
            def rows(f,ts,k):
                return tuple(I(f,t,k+1)-X*I(f,t,k) for t in ts)
            P=rows(w,(a,b,c),0); Q=rows(w,(a,b,c),1)
            f=(b-a)*P[0]*P[1]*Q[2]+(a-c)*P[0]*P[2]*Q[1]+(c-b)*P[1]*P[2]*Q[0]
            h=rows(v,(a,b),0)
            g=(b-X)*h[1]*P[0]-(a-X)*h[0]*P[1]
            return f,g,h
        def res(f,g):return int(f.resultant(g))
    assert len(nodes)==6 and len(set(nodes))==6
    norms=[1]*4; count=0
    for a,b,c in permutations(nodes,3):
        f,g,h=data(a,b,c)
        out=(int(f[3]),int(g[3]),res(f,g),prod(res(f,t) for t in h))
        assert all(v%p for v in out)
        norms=[v*w%p for v,w in zip(norms,out)]
        count+=1
    assert count==120 and all(norms)
    print(p,count,'ordered triples; cubic leading coefficients and resultant guard products:',*norms)

