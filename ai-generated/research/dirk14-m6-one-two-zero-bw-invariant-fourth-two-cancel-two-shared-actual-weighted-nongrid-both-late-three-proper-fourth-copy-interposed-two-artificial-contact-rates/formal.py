"""Characteristic-zero fixed-rate factor proof."""
from hashlib import sha256
from json import loads
from os import environ,pathsep
from pathlib import Path
from sys import argv
from flint import fmpq,fmpq_mpoly_ctx
assert argv[1:] in ([],['direct'])
here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(t.split('\t') for t in (here/'PINNED.tsv').read_text().splitlines()[1:])
n,d=next((n,d) for n,d in pins.items() if n.endswith('-fourth-local-norm-with-debit'))
loc=next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
         sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==d)
T=loads((loc/'coeffs.json').read_text())
C=fmpq_mpoly_ctx.get(('b','c','u','v','z'));b,c,U,V,z=C.gens()
F=C.from_dict({tuple(e):fmpq(m,n) for e,m,n in T['F']})
R=C.from_dict({tuple(e):fmpq(m,n) for e,m,n in T['R']})
L=2*b**3-3*b*b*c+b*c*c-6*(c-1)*(c-2)*U
assert F.subs({3:0})==c**4*(b-1)*U*L/72
assert R.subs({4:0})==c*(b*b-6*U)*(b**3-6*U)*(b*b*(b+c)-6*(c+1)*U)
atc=sum(fmpq(m,n)*b**i*c**(j+h)*U**k for (i,j,k,_,h),m,n in T['R'])
assert (atc%L).is_zero()
assert L.subs({1:2})==2*b*(b-1)*(b-2)
print("Exact artificial V=0, z=c and z=0 divisions and their pole guard verified.")

