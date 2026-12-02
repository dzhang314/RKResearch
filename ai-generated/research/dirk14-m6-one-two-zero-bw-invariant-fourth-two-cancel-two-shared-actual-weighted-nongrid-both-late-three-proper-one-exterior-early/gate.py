#!/usr/bin/env python3
"""Fixed clock guards for an early solitary exterior and its fourth pure contact."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import combinations,permutations,product
from math import prod
from sys import argv
from pathlib import Path
from os import environ,pathsep
from types import ModuleType
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
import gc
if not direct:gc.disable()
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-three-proper-two-exterior-first-copy-fourth'))
f=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
       sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
q=parse(f.read_text(),filename=str(f))
assert isinstance(q.body[-1],For) and not any(isinstance(t,For) for t in q.body[:-1])
J4=ModuleType('prior_clock_ring');J4.__file__=str(f)
exec(compile(Module(body=q.body[:-1],type_ignores=q.type_ignores),str(f),'exec'),J4.__dict__)
J,C=J4.J,J4.C
if direct:E,RR=J4.E,J4.RR
else:from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx


from json import loads
cof=loads((here/'cofactors.json').read_text())
def hpoly(a,b,p,which):
    if which==0:return (a*a*b%p,a*(a-4*b)%p,(a+b)%p)
    return (a*b*(a+b)%p,(a*a+b*b-4*a*b)%p)

def factors(p,a,b,which):
    f=hpoly(a,b,p,which)
    if direct:
        q=E.sc(f,E.inv(f[-1]))
        rr=tuple(w for w in range(p) if not C.mod_at(q,w,p))
        buf=[]
        for r in rr:
            g=(-r%p,1);q,rem=RR.quotrem(q,g)
            assert not rem
            buf.append(g)
        if len(q)>1:buf.append(q)
        assert len(f)-1==sum(len(g)-1 for g in buf)
        assert E.prodpoly(buf)==E.sc(f,E.inv(f[-1]))
        assert RR.squarefree(E.sc(f,E.inv(f[-1])))==E.sc(f,E.inv(f[-1]))
        return tuple(buf)
    R=fmpz_mod_poly_ctx(p);f=R(list(f));u,fac=f.factor()
    assert f.degree()==2-which and all(m==1 for _,m in fac) and sum(g.degree() for g,m in fac)==f.degree()
    return tuple(g for g,m in fac)

def I(K,ts,t):
    if direct:
        q=[K(0),K(1)]
        for s in ts:
            r=[K(0)]*(len(q)+1)
            for i,v in enumerate(q):r[i]-=s*v;r[i+1]+=v
            q=r
    else:
        # Exact anchored hull from its elementary symmetric coefficients.
        n=len(ts)
        q=[K(0)]+[(-1)**(n-i)*sum(prod(v) for v in combinations(ts,n-i)) for i in range(n+1)]
    return sum(v*t**(i+1)/(i+1) for i,v in enumerate(q))

for p in (202751,202987):
    if direct:
        ns=E.set_prime(p,True); RR.init(E,p,(0,1))
    else:
        R0=fmpz_mod_poly_ctx(p)
        u,fs=R0(list(C.D)).factor()
        assert int(u)==429 and len(fs)==6 and all(f.degree()==m==1 for f,m in fs)
        ns=tuple(sorted(int(-f[0]/f[1]) for f,m in fs))
    ps={ (i,a,b):factors(p,a,b,i) for i in (0,1) for a,b in permutations(ns,2) }
    for mode in range(3):
        n=0;gs=[1]*6; i=mode//2
        for a,b in permutations(ns,2):
            for f in ps[i,a,b]:
                if direct:
                    k=len(f)-1; RR.init(E,p,f)
                    K,z=RR.B,RR.B((0,1))
                    def norm(r):return r.norm()%p
                else:
                    k=f.degree()
                    K=fq_default_ctx(modulus=f,var='z',check_prime=False,check_modulus=False); z=K.gen()
                    def norm(r):return int(r**((p**k-1)//(p-1)))%p
                zz=K(0);one=K(1)
                assert z!=zz and z!=one and all(z!=K(t) for t in ns)
                ts=(z,K(a),K(b)) if mode==0 else (K(a),z,K(b)) if mode==1 else (K(a),K(b),z)
                P,Q,R=ts
                q,r=Q/P,R/P
                delta=q*q-4*q+1
                assert all(v!=zz for v in (delta,q-2,2*q-1,r))
                assert r*delta+q*(q+1)==zz
                assert I(K,(one,q,r),r)!=zz
                for c in ns:
                    if c in (a,b):continue
                    s=K(c)/P
                    S=(one,q,r,s)
                    def val(data):
                        top=max(i for i,j,a,b in data);bot=max(j for i,j,a,b in data)
                        u=tuple(q**j for j in range(top+1)); v=tuple(s**j for j in range(bot+1))
                        return sum(K(a)/K(b)*u[i]*v[j] for i,j,a,b in data)
                    ans=(delta,(q-2)*(2*q-1),I(K,S[:3],r),I(K,S,s),*(val(t) for t in cof[mode]))
                    assert all(v!=zz for v in ans)
                    gs=[v*norm(w)%p for v,w in zip(gs,ans)]
                    n+=k
        assert n==(240 if mode<2 else 120) and all(gs)
        print(p,mode,n,'complete fixed places; half/double, two true primitives and cofactor norms:',*gs,flush=True)

