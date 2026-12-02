#!/usr/bin/env python3
"""Actual signed exterior and cleared scalar mean, with exact first valuation factor."""
from hashlib import sha256
from json import dumps,loads
from os import environ,pathsep
from pathlib import Path
from sys import argv
from flint import fmpq
assert argv[1:] in ([],['direct'])
direct0=bool(argv[1:]); here=Path(__file__).resolve().parent
roots=tuple(Path(r).resolve() for r in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
def packet(suffix):
    n,h=next((n,h) for n,h in pins.items() if n.endswith(suffix))
    return next(r/n for r in roots if (r/n/'SHA256SUMS').is_file() and
                sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==h)
mn=packet('-fourth-copy-interposed-exterior-mean')
d=(mn/'formal.py').read_text()
assert d.count('\ndef pcheck(')==1
exec(d.split('\ndef pcheck(')[0])
assert direct0==direct
ts=(a,b,c)
T4=ts+(z,)
m0=60*M0/z**3; m1=60*M1/z**3
q5=poly_hull(T4)
P=Rat(0)
for i,t in enumerate(ts):
    coeff0=-av(q5,t)
    for j,s in enumerate(ts):
        if j!=i:coeff0=coeff0*(s-z)*D[j]*(m1-s*m0)/(t-s)
    P=P+coeff0
B_X=K1(X)-X*H(X)-sum(d*(t-X)*w for d,t,w in zip(D+(W,),T4,g(X)))
assert P.n.degrees()==(9,9,2,2,7) and P.d.degrees()[2:]==(0,0,0)
assert B_X.n.degrees()==(19,21,6,7,9)
assert F.n.degrees()[2:]==(2,2,0)
# The true cleared polynomial P at a base point contains two mean factors.
# Verify the other exact factor directly on its V-resultant.
Y=det(F.n,P.n,3,2,2)
assert Y.degrees()[2:]==(8,0,14)
assert (Y%(Um**2)).is_zero()
obj={key:[[list(map(int,ix)),int(v.numerator),int(v.denominator)] for ix,v in sorted(w.to_dict().items())]
     for key,w in (('F',F.n),('P',P.n),('B',B_X.n))}
vec=loads((mn/'coeffs.json').read_text())
assert vec['F']==obj['F']
data=dumps(obj,sort_keys=True,separators=(',',':'))+'\n'
out=here/'coeffs.json'
assert out.read_text()==data
print("Exact physical filtered source and cleared scalar mean: bidegree/clock caps and U^2 inner refund verified.")

