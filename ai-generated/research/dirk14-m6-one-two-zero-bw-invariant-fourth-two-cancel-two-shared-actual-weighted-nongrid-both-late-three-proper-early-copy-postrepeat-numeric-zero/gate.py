#!/usr/bin/env python3
"""Complete finite clock degrees and actual third/fourth raw comparisons."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import permutations
from json import loads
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
C=loads((here/'form.json').read_text())

def table(p,b,c,s):
    dz=max(k[2] for k,n,d in C[s])
    dr=max(k[3] for k,n,d in C[s])
    out=[[0]*(dz+1) for _ in range(dr+1)]
    for (i,j,k,l),n,d in C[s]:
        out[l][k]=(out[l][k]+n*pow(d,-1,p)*pow(b,i,p)*pow(c,j,p))%p
    return out

def pi(u,w,z):
    return -3*z*z+5*(u+w)*z-10*u*w

for p in (202751,202987):
    assert all(p%i for i in range(2,isqrt(p)+1))
    nodes=L.prime_nodes(p)
    assert len(set(nodes))==6 and not ({0,1}&set(nodes))
    assert all(L.at(L.C.D,t)%p==0 for t in nodes)
    n,lp=0,1
    guards=[1]*5
    results=[[1]*3 for _ in range(3)]
    for a,b0,c0 in permutations(nodes,3):
        b,c=(t*pow(a,-1,p)%p for t in (b0,c0))
        pp=table(p,b,c,'P')[0]
        assert len(pp)==16 and pp[-1]
        lp=lp*pp[-1]%p
        if direct:
            parts=(tuple(v*pow(pp[-1],-1,p)%p for v in pp),)
        else:
            f=L.fmpz_mod_poly_ctx(p)(pp)
            lead,factors=f.factor()
            assert int(lead)==pp[-1]
            assert prod((q**k for q,k in factors),start=L.fmpz_mod_poly_ctx(p)([int(lead)]))==f
            parts=tuple(g for g,k in factors for _ in range(k))
        ft,gt=(table(p,b,c,k) for k in ('F','G'))
        for f in parts:
            K,R,z,nm,d=L.field(p,f)
            n+=d
            a1,b1,c1=map(K,(1,b,c))
            zero=K(0)
            def at(xs):return L.at(tuple(map(K,xs)),z)
            fs,gs=(list(map(at,u)) for u in (ft,gt))
            gs0=tuple(gs)
            pis=tuple(pi(u,w,z) for u,w in ((b1,c1),(a1,c1),(a1,b1)))
            geom=prod(z-K(t) for t in (0,1,b,c))*prod(pis)
            assert geom!=zero and nm(geom)
            f2=fs[2]
            assert f2!=zero and nm(f2)
            if direct:
                # Fixed two-step pseudo-reduction avoids the FLINT quotient.
                for k in (3,2):
                    q=gs[k]
                    v=[w*f2 for w in gs]
                    for i,u in enumerate(fs): v[k-2+i]-=q*u
                    assert v[k]==zero
                    gs=v
                gs=[u/(f2*f2) for u in gs]
            else:
                g=R(gs)%R(fs)
                gs=[g[i] for i in range(4)]
            assert gs[2]==gs[3]==zero and gs[1]!=zero and nm(gs[1])
            rho=-gs[0]/gs[1]
            hs=((a1-b1)*(a1-c1),b1*(b1-a1)*(b1-c1),c1*(c1-a1)*(c1-b1))
            x0=tuple(u/h for u,h in zip(pis,hs))
            sig=-(x0[0]+rho*x0[1])/x0[2]
            for i,u in enumerate((geom,f2,gs[1],rho,sig)):
                assert u!=zero and nm(u)
                guards[i]=guards[i]*nm(u)%p
            assert L.at(fs,rho)==L.at(gs0,rho)==zero
            for j in range(3):
                for k,u in enumerate(E.forms(K,R,b1,c1,z,rho,sig,j)[:3]):
                    assert u!=zero and nm(u)
                    results[j][k]=results[j][k]*nm(u)%p
    assert n==1800 and lp and all(guards) and all(u for s in results for u in s)
    print(p,n,'complete clock degrees; leader and five unit-guard products:',lp,*guards,flush=True)
    print(p,'all three earlier slots, products of the three unit padded contact norms:',results,flush=True)
