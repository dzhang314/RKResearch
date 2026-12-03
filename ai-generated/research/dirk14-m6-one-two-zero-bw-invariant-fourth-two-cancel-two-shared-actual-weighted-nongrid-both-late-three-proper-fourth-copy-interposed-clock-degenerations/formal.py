"""Characteristic-zero rate-polynomial caps and guarded projection identities."""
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
C=fmpq_mpoly_ctx.get(('b','c','u','z'));b,c,U,z=C.gens()
assert all(v==0 for (_,_,_,v,_),_,_ in T['R'])
R=C.from_dict({(b,c,u,z):fmpq(m,n) for (b,c,u,_,z),m,n in T['R']})
def coeff(f,j,k):
    return C.from_dict({tuple(v if i!=j else 0 for i,v in enumerate(ix)):n
                        for ix,n in f.to_dict().items() if ix[j]==k})
L=b*(2*b-c)*(b-c)-6*(c-1)*(c-2)*U
assert R.degrees()[2:]==(3,2)
assert coeff(R,2,3)==216*(z-1)*((c*c-4*c+1)*z+c*c+c)
r0,r1,r2=(coeff(R,3,k) for k in range(3))
d=r1*r1-4*r2*r0
assert d.degrees()[2]==6 and coeff(d,2,6)==216**2*(2*c*c-3*c+1)**2
assert R.subs({3:1}).degrees()[2]==2
rb=r0+r1*b+r2*b*b; rc=r0+r1*c+r2*c*c
assert coeff(rb,2,0).is_zero() and rb.degrees()[2]==3
q,r=divmod(rc,L)
assert r.is_zero() and q.degrees()[2]==2
print("Characteristic-zero leading, double-root and all three proper-clock rate equations verified.")

