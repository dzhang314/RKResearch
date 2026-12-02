#!/usr/bin/env python3
"""Exact constant coefficient of the remaining quadratic clock eliminant."""
from hashlib import sha256
from json import loads
from os import environ,pathsep
from pathlib import Path
from sys import argv
from flint import fmpq,fmpq_mpoly_ctx
assert argv[1:] in ([],['direct'])
here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
mn,hh=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-interposed-exterior-mean'))
loc=next(r/mn for r in roots if (r/mn/'SHA256SUMS').is_file() and
         sha256((r/mn/'SHA256SUMS').read_bytes()).hexdigest()==hh)
C=fmpq_mpoly_ctx.get(("b","c","u"));b,c,u=C.gens()
d=loads((loc/'coeffs.json').read_text())['R']
r0=C.from_dict({(i,j,k):fmpq(n,v) for (i,j,k,l,m),n,v in d if m==0})
q=c*(b*b-6*u)*(b**3-6*u)*(b**3+b*b*c-6*(c+1)*u)
v,r=divmod(r0,q)
assert r.is_zero() and set(v.to_dict())=={(0,0,0)} and v.leading_coefficient()
print("Exact constant clock coefficient: outside the excluded ratios only one possible second ratio can zero it.")

