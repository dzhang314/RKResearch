#!/usr/bin/env python3
"""All exact fixed proper triples in the pre-copy exterior obstruction."""
from itertools import permutations
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
D=(1,-27,225,-825,1485,-1287,429)
if direct:
    name,h=next((n,h) for n,h in pins.items() if n.endswith('-straddle-first-gap-clock'))
    src=next(r/name/'poly_engine.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
             sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
    spec=spec_from_file_location('independent_exact_clock_library',src)
    e=module_from_spec(spec); spec.loader.exec_module(e)
for p in (202751,202987):
    if direct:
        nodes=e.set_prime(p,True)
        assert e.prodpoly(tuple((-r%p,1) for r in nodes))==tuple(t*pow(429,-1,p)%p for t in D)
    else:
        from flint import fmpz_mod_poly_ctx
        R=fmpz_mod_poly_ctx(p); unit,fs=R(list(D)).factor()
        assert int(unit)==429 and len(fs)==6 and all(f.degree()==k==1 for f,k in fs)
        nodes=tuple(sorted(int(-f[0]/f[1]) for f,k in fs))
    assert len(nodes)==6 and len(set(nodes))==6 and 0 not in nodes and 1 not in nodes
    vals=[1]*4; n=0
    for a,b,c in permutations(nodes,3):
        if direct:
            z=(c,2*a+2*b-3*c,3*a*b-a*c-b*c,
               5*a*a*b+5*a*b*b-c*(a*a+5*a*b+b*b))
        else:
            z=(c,2*(a+b)-3*c,3*a*b-(a+b)*c,
               5*a*b*(a+b)-c*((a+b)**2+3*a*b))
        assert all(w%p for w in z)
        vals=[u*v%p for u,v in zip(vals,z)]
        n+=1
    assert n==120 and all(vals)
    print(p,n,'complete proper placements; all four denominator/resultant factor norms:',*vals)

