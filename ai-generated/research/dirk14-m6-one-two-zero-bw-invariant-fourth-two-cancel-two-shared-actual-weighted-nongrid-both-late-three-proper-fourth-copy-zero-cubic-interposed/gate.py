#!/usr/bin/env python3
"""Actual zero-cubic fourth copy, then first exterior before the repeat."""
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
    name,h=next((n,h) for n,h in pins.items() if n.endswith(suffix))
    return next(r/name for r in roots if (r/name/'SHA256SUMS').is_file() and
                sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
src=folder('-fourth-copy-no-prior-clock-locus')/'gate.py'
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
L=ModuleType('paid_fourth_clock'); L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)

def profile(K,R,a,b,c):
    z,zero=K(1),K(0); x=R([zero,z]);ts=(a,b,c);T=ts+(z,)
    interp,at,taps,card=L.interp,L.at,L.taps,L.basis
    M3,M4=card(K,ts,True),card(K,T,True)
    S2,S3,S4=card(K,ts[:2],False),card(K,ts,False),card(K,T,False)
    e=a**3/6
    m=taps(M4,(z/2,z/3,z/4,z/5))
    assert m[-1]==zero and all(t!=zero for t in m[:3])
    U=-e*(c-a)*m[0]/((c-b)*m[1]); V=e*(b-a)*m[0]/((c-b)*m[2])
    assert U!=zero and V!=zero
    ds=(e,U,V)
    t0=(b**3/6-U)/(a*(b-a)); delta=b/2-t0*a/b
    L4=interp(S2,(3*a/2,a+b+b**3*(b-2*a)/(12*U)))
    H=interp(S2,(a/2,delta+e*t0/U))
    Y=taps(M3,(c*c/2,c**3/3+V,c**4/4+V*at(L4,c)))
    assert sum(t*d for t,d in zip(Y,ds))==V*at(H,c)
    rows=((a/2,zero,zero),(t0,delta,zero),Y)
    L5=interp(S3,tuple((sum(t**4*w for t,w in zip(ts,row))-s**5/5)/D for s,D,row in zip(ts,ds,rows)))
    K1=interp(S3,tuple(sum(t*d*w for t,d,w in zip(ts,ds,row))/D for D,row in zip(ds,rows)))
    def g(X, profiles=(L4,L5)):
        return taps(M4,(zero,z,at(profiles[0],X),at(profiles[1],X)))
    L6=interp(S4,tuple((sum(t**5*w for t,w in zip(ts,row))-s**6/6)/D for s,D,row in zip(ts,ds,rows))
                 +(sum(t**5*w for t,w in zip(T,g(z))),))
    H,L4,K1,L5,L6=(R(list(t)) for t in (H,L4,K1,L5,L6))
    q=tuple(sum(prod(s) for s in combinations(T,k)) for k in (1,2,3))
    J=L6-L5*q[0]+L4*q[1]-q[2]
    assert J.degree()<=3 and J(z)==zero
    B=K1-x*H-sum(w*d*(R([t])-x) for w,d,t in zip(g(x),ds,ts))
    assert B.degree()<=3
    Q=R([J[1]+z*J[2]+z*z*J[3],J[2]+z*J[3],J[3]])
    assert Q*(x-z)==J
    h=L.padded(K,Q,B,2,3)
    return (*m[:3],U,V,Q[2],B[3],h)

def cubic(p,ts):
    a,b,c=ts
    return L.factors(p,(-30*a*b*c%p,20*(a*b+a*c+b*c)%p,-15*(a+b+c)%p,12))

for p in (202751,202987):
    ns=L.prime_nodes(p)
    parts={q:cubic(p,q) for q in combinations(ns,3)}
    count=0; checks=[1]*8
    for nodes in permutations(ns,3):
        for f in parts[tuple(sorted(nodes))]:
            K,R,z,norm,k=L.field(p,f)
            zero,one=K(0),K(1)
            assert z!=zero and z!=one and all(z!=K(t) for t in ns)
            a,b,c=(K(t)/z for t in nodes)
            vs=profile(K,R,a,b,c)
            assert all(t!=zero for t in vs), (p,nodes,vs)
            checks=[u*norm(t)%p for u,t in zip(checks,vs)]
            count+=k
    assert count==360 and all(checks)
    print(p,count,'complete zero-cubic fourth places; pure tap, ratio, leading and padded-resultant norms:',*checks,flush=True)

