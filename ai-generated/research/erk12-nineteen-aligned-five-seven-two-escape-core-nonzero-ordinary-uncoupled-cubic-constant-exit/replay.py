#!/usr/bin/env python3
# Reuse the pinned literal donor inversion; change only the terminal marker and its projections.
from hashlib import sha256
from pathlib import Path
import sys

p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'erk12-nineteen-aligned-five-seven-two-escape-core-complementary-coupled-radial-origin-root-complete'/'replay.py'
raw=p.read_bytes()
assert sha256(raw).hexdigest()=='4055f70d98a14ddc68fe40466652700ab8ec399e960a4669a13c55d1099cdea4'
src=raw.decode()
split='from flint import fmpq_mpoly_ctx\n'
assert src.count(split)==1
# The unchanged earlier raw-inlet veto is the cited original theorem.
src='import sympy as sp\n'+split+src.split(split,1)[1]
changes=[
 ["L,rr=divmod(16*D(S*t)-S**3*T*D(2*t),S-2);assert rr==0","L,rr=divmod(16*S*D(S*t)-2*S**3*T*D(2*t),S*(S-2));assert rr==0"],
 ["M=16*S*B*D(r*t)-r**3*T*H*D(2*t)","M=16*S*B*D(r*t)-2*r**2*T*H*D(2*t)"],
 ["q.degrees()==(68,0,0)","q.degrees()==(75,0,0)"],
 ["J0*S**15*(S-2)**7","J0*S**10*(S-2)**5"],
 ["D(4*t)-2*D(2*t)","D(4*t)-D(2*t)"],
 ["assert cs(L,4).degrees()==(0,4,0) and cs(Q,4).gcd(cs(B,4)).degrees()==(0,0,0)","assert cs(L,4).degrees()==(0,5,0) and cs(Q,4).gcd(cs(B,4)).degrees()==(0,0,0)"],
 ["assert Jr.count_roots()==22","assert Jr.degree()==75"],
 ["guarded degree-68 scale projection, with 22 real scales","guarded degree-75 scale projection"],
 ["j.degree()==68","j.degree()==75"],
 ["  Fd=lambda yy: 132*yy**5-330*yy**4+300*yy**3-120*yy*yy+20*yy-1","  Fd=lambda yy: yy*(132*yy**5-330*yy**4+300*yy**3-120*yy*yy+20*yy-1)"],
 ["  k0=-frac(3,4)*D2","  k0=-frac(3,4)*(2*t0*D2)"],
 ["  assert k0*W9==D8","  assert k0*W9==t0*r0*D8"],
 ["/pfit(vv)for vv,w","/vfit(vv)for vv,w"],
 ["   p0=pfit(x)if raw else Z(0)","   p0=Vx"],
 ["   cut=prod(x-z for z in (zs if raw else [F(2),a,r0]))","   cut=x*prod(x-z for z in (zs if raw else [F(2),a,r0]))"],
 ["   assert [u.degree()for u in Ds]==([3,2,2,2]if raw else[4,3,3,3]) and gh.degree()==0","   assert [u.degree()for u in Ds]==([2,2,2,2]if raw else[3,3,3,3]) and gh.degree()==0"],
 ["assert degrees=={False:68,True:68}","assert degrees=={False:75,True:75}"],
 ["All 68 scale residues","All 75 scale residues"],
]
for old,new in changes:
 assert src.count(old)==1,old
 src=src.replace(old,new,1)
exec(compile(src,'constant-marker-original-rows','exec'),{})
