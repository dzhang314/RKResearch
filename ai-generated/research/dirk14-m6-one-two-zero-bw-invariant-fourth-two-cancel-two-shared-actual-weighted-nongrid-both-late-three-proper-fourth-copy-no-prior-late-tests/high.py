#!/usr/bin/env python3
"""True high continuations of the actual exterior-free fourth-copy opening."""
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
L=ModuleType('paid_moving_clock'); L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)

def common(K,R,f,g):
    if not direct:return f.gcd(g)
    while g.degree()>=0:f,g=g,f.rem(g)
    return f*(K(1)/f[f.degree()])

def four(K,R,ts,ds):
    a,b,c,z=ts; e,U,V=ds; one,zero=K(1),K(0)
    T=(b**3/6-U)/(a*(b-a)); delta=b/2-T*a/b
    interp,at,taps,card=L.interp,L.at,L.taps,L.basis
    M3,M4=card(K,ts[:3],True),card(K,ts,True)
    S2,S3,S4=card(K,ts[:2],False),card(K,ts[:3],False),card(K,ts,False)
    L4=interp(S2,(3*a/2,a+b+b**3*(b-2*a)/(12*U)))
    H=interp(S2,(a/2,delta+e*T/U))
    Y=taps(M3,(c*c/2,c**3/3+V,c**4/4+V*at(L4,c)))
    rows=((a/2,zero,zero),(T,delta,zero),Y)
    if direct:assert sum(x*d for x,d in zip(Y,ds))==V*at(H,c)
    m5=tuple((sum(x*t**4 for x,t in zip(row,ts[:3]))-s**5/5)/D
             for row,s,D in zip(rows,ts[:3],ds))
    k1=tuple(sum(x*t*d for x,t,d in zip(row,ts[:3],ds))/D for row,D in zip(rows,ds))
    L5,K1=interp(S3,m5),interp(S3,k1)
    def g(X):
        return taps(M4,(zero,one,at(L4,X),at(L5,X)))
    pair=g(z)
    assert sum(x*d*(t-z) for x,t,d in zip(pair,ts,ds))==at(K1,z)-z*at(H,z)
    m6=tuple((sum(x*t**5 for x,t in zip(row,ts[:3]))-s**6/6)/D
             for row,s,D in zip(rows,ts[:3],ds)) + (sum(x*t**5 for x,t in zip(pair,ts)),)
    kz=tuple(sum(x*t*(t-z)*d for x,t,d in zip(row,ts[:3],ds))/D
             for row,D in zip(rows,ds)) + (sum(x*t*(t-z)*d for x,t,d in zip(pair,ts,ds)),)
    L6,Kz=interp(S4,m6),interp(S4,kz)
    return (H,L4,K1,L5,Kz,L6),g

def eta0(K,R,ts,ds,bands,r):
    one,zero=K(1),K(0); x=R([zero,one])
    H,L4,K1,L5,Kz,L6=bands
    z=ts[-1]; at=L.at
    M=L.basis(K,ts+(r,),True)
    Y=L.taps(M,tuple(R([r**(i+2)/(i+2)])+x*k for i,k in enumerate((zero,one,at(L4,r),at(L5,r),at(L6,r)))))
    d0=tuple(t*(s-z) for t,s in zip(ds,ts[:3]))
    f=sum(y*k for y,k in zip(Y,d0))+x*Y[-1]*(r-z)-x*(at(K1,r)-z*at(H,r))
    g=sum(y*k*t for y,k,t in zip(Y,d0,ts[:3]))+x*Y[-1]*(r*(r-z))-x*at(Kz,r)
    return f,g

def eta1(K,R,ts,ds,bands,g):
    one,zero=K(1),K(0); x=R([zero,one])
    H,L4,K1,L5,Kz,L6=(R(list(t)) for t in bands)
    z=ts[-1]
    e=tuple(sum(prod(q) for q in combinations(ts,k)) for k in (1,2,3))
    J=L6-L5*e[0]+L4*e[1]-e[2]
    Gol=Kz-x*(K1-H*z)-sum(yt*d*(t-z)*(R([t])-x) for yt,d,t in zip(g(x),ds,ts[:3]))
    assert J.degree()<=3 and Gol.degree()<=3
    def divz(f):
        assert f(z)==zero
        d=[f[3],f[2]+z*f[3],f[1]+z*(f[2]+z*f[3])]
        q=R(d[::-1])
        assert q*(x-z)==f
        return q
    return divz(J),divz(Gol)

def cubic(p,ts):
    a,b,c=ts
    return L.factors(p,(-10*a*b*c%p,5*(a*b+a*c+b*c)%p,-3*(a+b+c)%p,2))

for p in (202751,202987):
    ns=L.prime_nodes(p)
    parts={q:cubic(p,q) for q in combinations(ns,3)}
    count=finals=0; checks=[1]*9; end0=end1=1
    for a0,b0,c0 in permutations(ns,3):
        for f in parts[tuple(sorted((a0,b0,c0)))]:
            K,R,z,norm,k=L.field(p,f)
            zero,one=K(0),K(1)
            assert z!=zero and z!=one and all(z!=K(t) for t in ns)
            a,b,c=(K(t)/z for t in (a0,b0,c0)); ts=(a,b,c,one)
            F,G,pivots,Ds=L.figures(K,R,a,b,c,'cubic')
            assert F.degree()==G.degree()==3
            gg=common(K,R,F,G)
            assert gg.degree()==1 and gg[1]==one
            U=-gg[0]; V=Ds[2](U); e=Ds[0][0]
            assert U!=zero and V!=zero and e!=zero
            assert F(U)==G(U)==zero
            ds=(e,U,V)
            bands,g=four(K,R,ts,ds)
            vals=(z,)+pivots+(F[3],G[3],e,U,V)
            checks=[s*norm(t)%p for s,t in zip(checks,vals)]
            j1,g1=eta1(K,R,ts,ds,bands,g)
            h1=L.padded(K,j1,g1,2,2)
            if h1==zero:print('zero eta1',p,a0,b0,c0,f,j1,g1)
            assert h1!=zero
            end1=end1*norm(h1)%p
            for r0 in ns:
                if r0 in (a0,b0,c0):continue
                f0,g0=eta0(K,R,ts,ds,bands,K(r0)/z)
                assert f0.degree()<=2 and g0.degree()<=2
                h0=L.padded(K,f0,g0,2,2)
                if h0==zero:print('zero eta0',p,a0,b0,c0,r0,f,f0,g0)
                assert h0!=zero
                end0=end0*norm(h0)%p
                finals+=k
            count+=k
    assert count==360 and finals==1080 and all(checks) and end0 and end1
    print(p,count,finals,'complete places; base, cubic leading and ratio norms:',*checks,
          '; eta1 and eta0 padded-resultant norms:',end1,end0,flush=True)

