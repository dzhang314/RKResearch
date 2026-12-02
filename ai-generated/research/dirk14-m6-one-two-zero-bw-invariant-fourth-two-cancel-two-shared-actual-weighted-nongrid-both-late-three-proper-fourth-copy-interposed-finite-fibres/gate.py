#!/usr/bin/env python3
"""Finite fibres of the remaining fourth-copy interposed branch."""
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
mn,hh=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-interposed-exterior-mean'))
loc=next(r/mn for r in roots if (r/mn/'SHA256SUMS').is_file() and
         sha256((r/mn/'SHA256SUMS').read_bytes()).hexdigest()==hh)
C=loads((loc/'coeffs.json').read_text())
def ev(K,R,key,vals,ivar,n):
    z=K(0); a=[z]*(n+1)
    ps=[tuple(t**j for j in range(25)) for t in vals]
    for m,n0,d in C[key]:
        x=K(n0)/K(d)
        for i,v in enumerate(m):
            if i!=ivar:x=x*ps[i][v]
        a[m[ivar]]=a[m[ivar]]+x
    return R(a)
def ugcd(K,f,g):
    if not direct:return f.gcd(g)
    while g.degree()>=0:f,g=g,f.rem(g)
    return f*(K(1)/f[f.degree()]) if f.degree()>=0 else f

def inner(K,R,b,c,u,z):
    one,zero=K(1),K(0); vs=R([zero,one])
    t=(one,b,c); D=(R([one/6]),R([u]),vs)
    q=R([zero,one])
    for x in t:q=q*(R([zero,one])-x)
    q=q*(R([zero,one])-z)
    I=R([zero]+[q[i]/(i+1) for i in range(6)])
    def h(x):
        a0,a1=tuple(y for y in t if y!=x)
        return (-3*z*z+5*(a0+a1)*z-10*a0*a1)/(x*(x-a0)*(x-a1))
    M0=sum(v*h(x) for v,x in zip(D,t))
    M1=sum(v*h(x)*x for v,x in zip(D,t))
    P=R(0)
    for i,(x,v) in enumerate(zip(t,D)):
        c0=-I(x); rem=tuple(j for j in range(3) if j!=i)
        for j in rem:
            c0=c0*(t[j]-z)/(x-t[j])
        h0=R([c0])
        for j in rem:h0=h0*D[j]*(M1-M0*t[j])
        P=P+h0
    assert P.degree()<=3
    F=ev(K,R,'F',(b,c,u,zero,zero),3,2)
    return L.padded(K,F,P,2,3)

def outer(K,R,b,c,u):
    zp=tuple(K(i) for i in range(15)); zero=K(0)
    basis=L.basis(K,zp,False)
    ys=tuple(inner(K,R,b,c,u,t) for t in zp)
    J=R(list(L.interp(basis,ys)))
    assert J.degree()<=14 and J(K(15))==inner(K,R,b,c,u,K(15))
    G=ev(K,R,'R',(b,c,u,zero,zero),4,2)
    return L.padded(K,G,J,2,14),G[2],J[14]

for p in (202751,202987):
    ns=L.prime_nodes(p)
    if direct:
        K,R=L.RR.B,L.RR.Poly
        def norm(r):return r.norm()%p
    else:
        R=L.fmpz_mod_poly_ctx(p)
        K=lambda v:R([v])[0]
        def norm(r):return int(r)%p
    out=[1]*5; count=0; hits=[0,0]
    for a,b,c in permutations(tuple(map(K,ns)),3):
        one,zero=K(1),K(0); b,c=b/a,c/a
        uc=(b**3+b*b*c)/(6*(c+one))
        rr=ev(K,R,'R',(b,c,uc,zero,zero),4,2)
        assert rr[0]==zero
        r=rr[1] if rr[1]!=zero else rr[2]
        assert r!=zero
        for j,k in enumerate((7,11)):
            v=outer(K,R,b,c,one/k)
            if v[0]!=zero:break
        else:raise AssertionError((p,a,b,c))
        hits[j]+=1
        # Outer can be evaluated with exact padding even if either specializes.
        gs=(r,c+one,v[0],v[1],v[2])
        assert all(s!=zero for s in gs)
        out=[q*norm(v)%p for q,v in zip(out,gs)]
        count+=1
    assert count==120 and all(out)
    print(p,count,*hits,'complete proper placements; nonzero clock coefficient and padded nested witness norms:',*out,flush=True)

