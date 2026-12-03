#!/usr/bin/env python3
"""One proper shared two-print fold: raw erased fourth scalar collision."""
import contextlib,io
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import sympy as S
here=Path(__file__).resolve().parent.parent
a0=here/"dirk14-degree-seven-half-trapezoid-single-proper-overlap-cap"
a1=here/"dirk14-degree-seven-vertical-retap-four-proper-cap"
for path,sha in (
    (a0/"SHA256SUMS","4da07961ae00a3bdd546f921780b527528adfc44b8a15428858ff182ac9d0a9a"),
    (a0/"replay.py","84ed43292aa724d41742d22bf8e223be3ae31ddfa4c9764d7520b537c68095cf"),
    (a1/"SHA256SUMS","229a109d2e17755103b35d7daa037b60e02382a9601e8cc4479dd602f623365d"),
    (a1/"replay.py","08b98baf31cd4fb915f41537fae897eb7932e0d5c93fee8bdab8565e5703cd1b"),
):
 assert sha256(path.read_bytes()).hexdigest()==sha
with contextlib.redirect_stdout(io.StringIO()):
 m=run_path(str(a0/"replay.py"))
 v=m['first_three']()
 m["next_polar"](v)
 run_path(str(a1/"replay.py"))
x,r,t=m['x'],m['r'],m['t']
Q=S.Rational
h2,A1,A2,T4,R0,K=[v[k]for k in ('h2','A1','A2','T4','R0','K')]
za,ha=[m[k]for k in ('za','ha')]
J,card,at,dot,interp=[m[k]for k in ('J','card','at','dot','interp')]
A3=[S.cancel(J(p,za)+ha*at(p,2)+ha*Q(3,2)*at(p,3))for p in card([0,1,r,za])]
xs=[0,1,r,za];hs=[0,Q(1,6),h2,ha];rows=[A1,A2,A3]
T5=interp([1,r,za],[S.cancel((dot(A,[u**5 for u in xs])-y**6/6)/w)
                    for A,y,w in zip(rows,[Q(1),r,za],hs[1:])])
KK=lambda p:S.cancel(K(p)+T5*at(p,5))
C=x*(x-1)*(x-r)*(x-za)

nc=[S.fraction(KK(P))[0]for P in (C,x*C)]
F=m['F']
expect=-45*r**2*(r-1)**2*(r+1)**2*(2*r-1)*m['D']*F**2
assert S.cancel(S.resultant(nc[0],nc[1],t)-expect)==0
fl=m['field'](F)
assert fl(nc[0]).gcd(fl(nc[1]))==fl(t-(r+1))
assert fl(za-(r+1)).is_zero
print("The original raw erased-fourth scalar pair forces the actual third-clock collision in both real polar embeddings.")
