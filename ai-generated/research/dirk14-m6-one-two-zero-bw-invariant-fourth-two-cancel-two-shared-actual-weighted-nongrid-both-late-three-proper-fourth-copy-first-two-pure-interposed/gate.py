#!/usr/bin/env python3
"""First two individually pure, active third, and true fourth-copy interposed exterior."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import combinations,permutations
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:]); here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
def folder(suffix):
    n,h=next((n,h) for n,h in pins.items() if n.endswith(suffix))
    return next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==h)
src=folder('-fourth-copy-no-prior-clock-locus')/'gate.py'
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
L=ModuleType('paid_fourth_tables'); L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)

def profile(K,R,a,b,c,ns):
    one,zero=K(1),K(0);x=R([zero,one])
    dz=4*a*b-c*(a+b)
    assert dz!=zero
    z=a*b*c/dz
    assert z!=zero and z!=one and all(z!=t for t in ns)
    S=(a,b,c);T=S+(z,)
    interp,at,taps,card=L.interp,L.at,L.taps,L.basis
    M3,M4=card(K,S,True),card(K,T,True)
    J3,J4=card(K,S,False),card(K,T,False)
    e=a**3/6; U=b**3/6
    d0=taps(M3,(zero,one,3*c/2))[-1]
    assert d0!=zero
    V=c**3/6-c/(4*d0)
    assert V!=zero
    ds=(e,U,V)
    Y=taps(M3,(c*c/2,c**3/3+V,c**4/4+V*3*c/2))
    assert Y[-1]==c/4 and sum(t*d for t,d in zip(Y,ds))==V*c/2
    rows=((a/2,zero,zero),(zero,b/2,zero),Y)
    L5=interp(J3,tuple((sum(t**4*w for t,w in zip(S,row))-s**5/5)/D for s,D,row in zip(S,ds,rows)))
    K1=interp(J3,tuple(sum(t*d*w for t,d,w in zip(S,ds,row))/D for D,row in zip(ds,rows)))
    def g(y):
        return taps(M4,(zero,one,y*(3*one/2),at(L5,y)))
    m=taps(M4,(z*z/2,z**3/3,z**4/4,z**5/5)); G=g(z)
    a0=sum(d*(t-z)*v for d,t,v in zip(ds,S,m))
    b0=sum(d*(t-z)*v for d,t,v in zip(ds,S,G))-(at(K1,z)-z*z/2)
    assert b0!=zero
    W=-a0/b0
    tap=tuple(y+W*w for y,w in zip(m,G))
    assert sum(y*d for y,d in zip(tap,ds+(W,)))==W*z/2
    m6=tuple((sum(t**5*w for t,w in zip(S,row))-s**6/6)/D for s,D,row in zip(S,ds,rows))
    m6+=(sum(t**5*w for t,w in zip(T,G)),)
    L6=R(list(interp(J4,m6)))
    Q=R(list(L5))
    k=R(list(K1)); gpol=g(x)
    es=tuple(sum(prod(s) for s in combinations(T,j)) for j in (1,2,3))
    J=L6-Q*es[0]+x*(3*es[1]/2)-es[2]
    J_=R([J[1]+z*J[2]+z*z*J[3],J[2]+z*J[3],J[3]])
    assert J(z)==zero and J_*(x-z)==J
    H=k-x*x*(one/2)-sum(w*d*(R([t])-x) for w,d,t in zip(gpol,ds+(W,),T))
    assert H.degree()<=3 and J_.degree()<=2
    h=L.padded(K,J_,H,2,3)
    return dz,z,d0,V,b0,W,J_[2],H[3],h

for p in (202751,202987):
    ns=L.prime_nodes(p)
    if direct:
        K,R=L.RR.B,L.RR.Poly
        def norm(x):return x.norm()%p
    else:
        R=L.fmpz_mod_poly_ctx(p)
        K=lambda v:R([v])[0]
        def norm(x):return int(x)%p
    ks=tuple(map(K,ns)); Z=K(0); count=0; checks=[1]*9
    for a,b,c in permutations(ks,3):
        v=profile(K,R,a,b,c,ks)
        assert all(t!=Z for t in v),(p,a,b,c,v)
        checks=[q*norm(t)%p for q,t in zip(checks,v)]
        count+=1
    assert count==120 and all(checks)
    print(p,count,'complete first-two-pure places; clock, ratio, pivot, leading and padded-resultant norms:',*checks,flush=True)

