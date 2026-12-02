#!/usr/bin/env python3
"""Exact exceptional true fourth-copy ratios and their measured exterior."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
from json import loads
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:]); here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-no-prior-clock-locus'))
src=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
L=ModuleType('fixed_exact_clock_library'); L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)
C=loads((here/'coeffs.json').read_text())
def ev2(K,key,b,c):
    ans=K(0)
    bp=tuple(b**i for i in range(10)); cp=tuple(c**i for i in range(10))
    for (i,j,k,l,m),n,d in C[key]:
        assert not (k or l or m)
        ans+=K(n)/d*bp[i]*cp[j]
    return ans
def profile(K,R,b,c,case,clocks):
    one,zero=K(1),K(0); x=R([zero,one])
    D1=b*b*c-b*b-b*c-b+c; D2=b*c-3*b+c
    dg=2*b-3*c+2
    assert all(t!=zero for t in (D1,D2,b-2,2*b-1,dg,b+c+one,b+3*c+one))
    if case==0:
        ze=3*c-b-one; U=b/6; V=(3*c**4-2*b*c**3-2*c**3)/(6*D1); z=c*(b+one)/ze
        assert V!=c/6
        scale=(D1,ze)
    elif case==1:
        ze=2*c*c-3*b;U=b*b/6; V=(c**4-2*b*c*c)/(6*D2); z=b*c/ze
        assert V!=c*c/6
        scale=(D2,ze)
    else:
        du=6*(2*b-one)*(b-c)
        V1=ev2(K,'v1',b,c); z1=ev2(K,'z1',b,c)
        U=b**3*(b-2)*(c-one)/du
        V=-ev2(K,'v0',b,c)/V1; z=-ev2(K,'z0',b,c)/z1
        scale=(V1,z1)
    assert all(t!=zero for t in (U,V,z)) and all(z!=t for t in clocks)
    ts=(one,b,c); T=ts+(z,);e=one/6; D=(e,U,V)
    T0=(b**3/6-U)/(b-one); delta=b/2-T0/b
    interp,at,taps,card=L.interp,L.at,L.taps,L.basis
    M3=card(K,ts,True); M4=card(K,T,True)
    J2,J3=card(K,ts[:2],False),card(K,ts,False)
    L4=interp(J2,(3*one/2,one+b+b**3*(b-2)/(12*U)))
    H=interp(J2,(one/2,delta+e*T0/U))
    Y=taps(M3,(c*c/2,c**3/3+V,c**4/4+V*at(L4,c)))
    assert sum(w*d for w,d in zip(Y,D))==V*at(H,c)
    rows=((one/2,zero,zero),(T0,delta,zero),Y)
    L5=interp(J3,tuple((sum(t**4*w for t,w in zip(ts,row))-s**5/5)/d for row,s,d in zip(rows,ts,D)))
    K1=interp(J3,tuple(sum(t*w*d for t,w,d in zip(ts,row,D))/r for row,r in zip(rows,D)))
    m=taps(M4,(z*z/2,z**3/3,z**4/4,z**5/5))
    def g(y):return taps(M4,(zero,one,at(L4,y),at(L5,y)))
    gz=g(z)
    M0=sum(d*(t-z)*w for d,t,w in zip(D,ts,m))
    M1=sum(d*t*(t-z)*w for d,t,w in zip(D,ts,m))
    B1=sum(d*(t-z)*w for d,t,w in zip(D,ts,gz))-(at(K1,z)-z*at(H,z))
    assert M0!=zero and B1!=zero
    W=-M0/B1; X=M1/M0
    s4=tuple(u+W*v for u,v in zip(m,gz))
    assert sum(d*w for d,w in zip(D+(W,),s4))==W*at(H,z)
    B=at(K1,X)-X*at(H,X)-sum(d*(t-X)*w for d,t,w in zip(D+(W,),T,g(X)))
    q=x
    for t in T:q=q*(x-t)
    P=R([zero]+[q[i]/(i+1) for i in range(6)])
    Q=at(interp(J3,tuple(-P(t)/(d*(t-z)) for t,d in zip(ts,D))),X)
    end=B if B!=zero else Q
    assert end!=zero, (case,b,c,U,V,z,X)
    return (*scale,U,V,z,M0,B1,end),int(B==zero)

for p in (202751,202987):
    ns=L.prime_nodes(p)
    if direct:
        K,R=L.RR.B,L.RR.Poly
        def norm(r):return r.norm()%p
    else:
        R=L.fmpz_mod_poly_ctx(p)
        K=lambda v:R([v])[0]
        def norm(r):return int(r)%p
    for case in range(3):
        ns0=tuple(map(K,ns));vals=[1]*8;n=ex=0;zero=K(0)
        for a,b,c in permutations(ns0,3):
            g,need=profile(K,R,b/a,c/a,case,tuple(t/a for t in ns0))
            assert all(v!=zero for v in g)
            vals=[u*norm(v)%p for u,v in zip(vals,g)]
            n+=1; ex+=need
        assert n==120 and all(vals)
        print(p,case,n,ex,'fixed ratio places; two pivots, U/V/Z, mean/pivot and first nonzero high norm:',*vals,flush=True)

