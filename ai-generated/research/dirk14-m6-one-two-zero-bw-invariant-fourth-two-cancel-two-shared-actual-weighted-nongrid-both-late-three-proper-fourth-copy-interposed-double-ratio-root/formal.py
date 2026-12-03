"""Exact degree and leading term for the third-rate discriminant."""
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
C=fmpq_mpoly_ctx.get(('b','c','u','v'));b,c,U,V=C.gens()
assert all(z==0 for (_,_,_,_,z),_,_ in T['F'])
F=C.from_dict({(b,c,u,v):fmpq(m,n) for (b,c,u,v,_),m,n in T['F']})
def coeff(f,j,k):
    return C.from_dict({tuple(v if i!=j else 0 for i,v in enumerate(ix)):n
                        for ix,n in f.to_dict().items() if ix[j]==k})
a,e,d=(coeff(F,3,k) for k in range(3))
assert max(x.degrees()[2] for x in (a,e,d))==2 and d.degrees()[2]<=1
h=-c*(c-1)*(b-c)*(2*c-1)/2
assert coeff(e,2,2)==h
Q=e*e-4*a*d
assert Q.degrees()[2]==4 and coeff(Q,2,4)==h*h
print("Exact original third-rate discriminant cap and squared leading coefficient verified.")

