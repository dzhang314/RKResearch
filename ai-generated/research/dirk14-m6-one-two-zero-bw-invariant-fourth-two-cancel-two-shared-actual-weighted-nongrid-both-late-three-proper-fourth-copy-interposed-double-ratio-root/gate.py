#!/usr/bin/env python3
"""Complete genuine double third-rate fibres; no choice of a quadratic clock factor."""
from ast import For,Module,parse
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from sys import argv
assert argv[1:] in ([],['direct'])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(t.split('\t') for t in (here/'PINNED.tsv').read_text().splitlines()[1:])
n,d=next((n,d) for n,d in pins.items() if n.endswith('-fourth-copy-interposed-clock-degenerations'))
loc0=next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
          sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==d)
src0=loc0/'gate.py'
raw=src0.read_text().replace('h=Path(__file__).resolve().parent','h=Path('+repr(str(loc0))+')')
ast=parse(raw,filename=str(src0))
assert isinstance(ast.body[-1],For) and not any(isinstance(t,For) for t in ast.body[:-1])
exec(compile(Module(body=ast.body[:-1],type_ignores=ast.type_ignores),str(src0),'exec'))

def rad(p,b,c):
    rows=[[0]*3 for _ in range(3)]
    for (i,j,u,v,z),n,d in C['F']:
        assert z==0
        rows[v][u]=(rows[v][u]+n*pow(d,-1,p)*pow(b,i,p)*pow(c,j,p))%p
    q=tuple(sum(rows[1][i]*rows[1][k-i]-4*rows[2][i]*rows[0][k-i]
                  for i in range(3) if 0<=k-i<3)%p for k in range(5))
    assert q[-1]
    return tuple(x*pow(q[-1],-1,p)%p for x in q),q[-1]

for p in (202751,202987):
    ns=L.prime_nodes(p); products=[1]*10; tot=0
    for a,b,c in permutations(ns,3):
        b,c=b*pow(a,-1,p)%p,c*pow(a,-1,p)%p
        pol,lead=rad(p,b,c)
        KB,U=base(p,pol)
        f0,f1,f2=vals(KB,KB(b),KB(c),U,'F')
        r0,r1,r2=vals(KB,KB(b),KB(c),U,'R')
        assert f1*f1-4*f2*f0==KB(0)
        vv=-f1/(2*f2)
        K,R,z=tower(KB,r0/r2,r1/r2)
        K1=K
        b,c,U,V=map(K,(b,c,U,vv))
        gs=pp(K,R,b,c,U,V,z)
        data=(lead,f2.norm()%p,r2.norm()%p,*(x.norm()%p for x in gs[:-1]))
        assert len(data)==len(products) and all(data)
        products=[u*v%p for u,v in zip(products,data)]
        tot+=len(pol)-1
    assert tot==480 and all(products)
    print(p,tot,'complete rate degrees, two clock degrees per place; true pivots and paid determinant norms:',*products,flush=True)

