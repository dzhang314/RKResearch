#!/usr/bin/env python3
"""Characteristic-zero guard identities and exact homogeneous degree budgets."""
from hashlib import sha256
from json import loads
from os import environ,pathsep
from pathlib import Path
from sys import argv
from flint import fmpq,fmpq_mpoly_ctx

assert argv[1:] in ([],['direct'])
here=Path(__file__).resolve().parent
pins=dict(l.split('\t') for l in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-fourth-copy-interposed-exceptional-local-debit-repair'))
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
folder=next(r/name for r in roots if (r/name/'SHA256SUMS').is_file() and
            sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
T=loads((folder/'coeffs.json').read_text())
C=fmpq_mpoly_ctx.get(('a','b','c','z'));a,b,c,z=C.gens()
q,r=a,b
A1=q*q*r-q*q-q*r-q+r; A2=q*r-3*q+r
h=q**3*(q-2)*(r-1);k=(2*q-1)*(q-r)
assert h-q*k==q*(q-1)*A1
assert h-q*q*k==q*q*(q-1)*A2
assert h-q**3*k==-q**3*(q-1)*(2*q-3*r+2)
for j,(P,Q,R,S) in enumerate(((z,a,b,c),(a,z,b,c),(a,b,z,c))):
    def hom(key,d):
        return sum(fmpq(n,e)*P**(d-i-j)*Q**i*R**j for (i,j,*_),n,e in T[key])
    f,g,h=hom('v0',9),hom('v1',6),hom('z0',8)+S*hom('z1',7)
    assert tuple(x.degrees()[3] for x in (f,g,h))==((4,3,4),(4,4,4),(6,4,5))[j]
print("Exact exceptional factor removals and all three characteristic-zero homogeneous degree budgets verified.")

