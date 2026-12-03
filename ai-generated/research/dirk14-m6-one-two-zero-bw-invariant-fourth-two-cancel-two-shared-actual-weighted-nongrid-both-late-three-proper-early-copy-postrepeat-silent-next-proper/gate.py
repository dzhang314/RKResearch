#!/usr/bin/env python3
"""The exact linear pair clock and quadratic exterior at a signed-silent proper."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
from math import isqrt,prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(x.split('\t') for x in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-early-copy-no-exterior-silent-next-proper'))
s=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file()
       and sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
t=parse(s.read_text(),filename=str(s))
assert isinstance(t.body[-1],For) and not any(isinstance(u,For) for u in t.body[:-1])
E=ModuleType('early_physical_forms')
E.__file__=str(s)
exec(compile(Module(body=t.body[:-1],type_ignores=t.type_ignores),str(s),'exec'),E.__dict__)
L=E.L

def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]=(c[i+j]+u*v)%p
    return tuple(c)
def hull(t,p):
    return prodpoly(((-u,1) for u in t),p)
def prodpoly(q,p):
    r=(1,)
    for v in q:r=mul(r,v,p)
    return r
def at(q,x,p):
    return L.at(q,x)%p
def inte(q,x,p):
    return sum(t*pow(i+1,-1,p)*pow(x,i+1,p) for i,t in enumerate(q))%p
def pois(p,a,b,c,r):
    ss=a+b+c; tt=a*b+a*c+b*c; h=a*b*c
    k0=(-r**7*pow(42,-1,p)+ss*r**6*pow(30,-1,p)
        -tt*r**5*pow(20,-1,p)+h*r**4*pow(12,-1,p))%p
    k1=(r**6*pow(30,-1,p)-ss*r**5*pow(20,-1,p)
        +tt*r**4*pow(12,-1,p)-h*r**3*pow(6,-1,p))%p
    if direct:
        q=(0,)+hull((a,b,c,r),p)
        assert (k0,k1)==(inte((0,)+q,r,p),-inte(q,r,p)%p)
    return k0,k1

for p in (202751,202987):
    assert all(p%i for i in range(2,isqrt(p)+1))
    nodes=L.prime_nodes(p)
    assert len(set(nodes))==6 and not ({0,1}&set(nodes))
    assert all(at(L.C.D,t,p)==0 for t in nodes)
    count=n=0
    units=[1]*7
    exits=[[1]*3 for _ in range(3)]
    for a0,b0,c0,r0 in permutations(nodes,4):
        a=1
        b,c,r=(t*pow(a0,-1,p)%p for t in (b0,c0,r0))
        i0,i1=pois(p,a,b,c,r)
        assert i1
        z=-i0*pow(i1,-1,p)%p
        T=(a,b,c)
        rest=tuple(tuple(t for j,t in enumerate(T) if j!=i) for i in range(3))
        h=tuple(t*(t-u)*(t-w)%p for t,(u,w) in zip(T,rest))
        aa=tuple((-3*z*z+5*(u+w)*z-10*u*w)%p for u,w in rest)
        bb=tuple((-2*r**3+3*(u+w+z)*r*r-5*(u*w+u*z+w*z)*r+10*u*w*z)%p
                 for u,w in rest)
        if direct:
            assert all(z**3*pi%p==60*inte((0,)+hull((u,w,z),p),z,p)%p
                       for pi,(u,w) in zip(aa,rest))
            assert all(r**3*beta%p==60*inte((0,)+hull((u,w,z,r),p),r,p)%p
                       for beta,(u,w) in zip(bb,rest))
        assert z not in (0,1,b,c,r) and all(aa) and all(bb)
        ls=tuple(h0*(t-r)*e*pow(beta,-1,p)%p
                 for h0,t,e,beta in zip(h,T,(b-c,c-a,a-b),bb))
        pol=(0,0,0)
        for A,ell,h0,uv in zip(aa,ls,h,rest):
            ph=hull(uv,p)
            m=A*ell*pow(h0,-1,p)%p
            pol=tuple((v+m*w)%p for v,w in zip(pol,ph))
        assert pol[-1]
        g=(i1,z,prod(z-t for t in (a,b,c,r)),prod(aa),prod(bb),pol[-1])
        assert all(u%p for u in g)
        for i,u in enumerate(g):
            units[i]=units[i]*u%p
        if direct:
            parts=(tuple(v*pow(pol[-1],-1,p)%p for v in pol),)
        else:
            f=L.fmpz_mod_poly_ctx(p)(list(pol))
            lead,factors=f.factor()
            assert int(lead)==pol[-1]
            assert prod((q**k for q,k in factors),start=L.fmpz_mod_poly_ctx(p)([int(lead)]))==f
            parts=tuple(q for q,k in factors for _ in range(k))
        for f in parts:
            K,R,x,nm,d=L.field(p,f)
            n+=d
            b1,c1,z1=map(K,(b,c,z))
            Xg=prod(K(t)-x for t in T)
            assert Xg!=K(0) and nm(Xg)
            units[6]=units[6]*nm(Xg)%p
            rates=tuple(K(ell)/(K(t)-x) for ell,t in zip(ls,T))
            rb,rc=(u/rates[0] for u in rates[1:])
            assert all(u!=K(0) and nm(u) for u in rates)
            for slot in range(3):
                ds=E.forms(K,R,b1,c1,z1,rb,rc,slot)[:3]
                assert all(u!=K(0) and nm(u) for u in ds)
                exits[slot]=[v*nm(u)%p for v,u in zip(exits[slot],ds)]
        count+=1
    assert n==720 and count==360 and all(units) and all(u for s in exits for u in s)
    print(p,count,'ordered proper quadruples,',n,'complete exterior degrees; unit guard products:',*units)
    print(p,'three earlier slots, products of all three unit padded contact norms:',exits)
