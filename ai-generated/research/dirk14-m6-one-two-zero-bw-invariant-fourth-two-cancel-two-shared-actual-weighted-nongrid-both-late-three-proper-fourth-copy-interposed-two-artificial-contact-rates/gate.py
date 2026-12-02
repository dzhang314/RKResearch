#!/usr/bin/env python3
"""Two exact artificial clock-contact rate fibres, not presumed actual pair clocks."""
from ast import For,Module,parse
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from sys import argv
from math import prod
from itertools import permutations
assert argv[1:] in ([],['direct'])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(t.split('\t') for t in (here/'PINNED.tsv').read_text().splitlines()[1:])
n,d=next((n,d) for n,d in pins.items() if n.endswith('-fourth-copy-interposed-basepoint-local-debit-repair'))
loc=next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
         sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==d)
gate=loc/'gate.py'
s=gate.read_text().replace('here=Path(__file__).resolve().parent','here=Path('+repr(str(loc))+')')
tree=parse(s,filename=str(gate))
assert isinstance(tree.body[-1],For) and not any(isinstance(t,For) for t in tree.body[:-1])
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(gate),'exec'))

for p in (202751,202987):
    ns=L.prime_nodes(p)
    if direct:K0,R0=L.RR.B,L.RR.Poly
    else:
        R0=L.fmpz_mod_poly_ctx(p)
        K0=lambda v:R0([v])[0]
    for mode in range(2):
        count=0; out=[1]*8
        for a0,b0,c0 in permutations(ns,3):
            if direct:L.RR.init(L.E,p,(0,1))
            a,b,c=map(K0,(a0,b0,c0)); b,c=b/a,c/a
            one,zero=K0(1),K0(0)
            U=b*(2*b-c)*(b-c)/(6*(c-one)*(c-2)) if not mode else b*b*(b+c)/(6*(c+one))
            F=ev(K0,R0,'F',(b,c,U,zero,zero),3,2)
            Rr=ev(K0,R0,'R',(b,c,U,zero,zero),4,2)
            assert Rr.degree()==2 and F.degree()==2
            r=c if not mode else zero
            assert Rr(r)==zero
            x=-Rr[1]/Rr[2]-r
            assert x!=zero and all(x!=K0(t)/a for t in ns)
            def toint(t):return (t.a[0] if t.a else 0) if direct else int(t)
            if not mode:
                assert F[0]==zero
                vv=-F[1]/F[2]
                assert vv!=zero
                A,B,d=contact(K0,R0,b,c,U,vv,x)
                vals=(U,F[2],Rr[2],x,vv,A,B,d)
                count+=1
                nn=tuple(toint(v) for v in vals)
                out=[r*v%p for r,v in zip(out,nn)]
            else:
                fs=L.factors(p,tuple(toint(F[i]) for i in range(3)))
                aa,bb,cc,xx,ff,rr,ur=map(toint,(a,b,c,x,F[2],Rr[2],U))
                for part in fs:
                    K,R,v,norm,d=L.field(p,part)
                    b,c,U,x=map(K,(bb,cc,ur,xx))
                    assert v!=K(0)
                    A,B,dd=contact(K,R,b,c,U,v,x)
                    vals=(U,K(ff),K(rr),x,v,A,B,dd)
                    out=[t*norm(s)%p for t,s in zip(out,vals)]
                    count+=d
        assert count==120*(mode+1) and all(out)
        print(p,mode,count,'complete nonphysical-root rate fibres; guards and paid padded determinant norms:',*out,flush=True)

