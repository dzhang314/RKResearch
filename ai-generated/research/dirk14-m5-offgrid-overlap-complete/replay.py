#!/usr/bin/env python3
"""The canonical half-clock arbitrary-head pencil; all parameters stay formal."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import permutations
from os import environ,pathsep
from pathlib import Path

HERE=Path(__file__).resolve().parent
PACKET="dirk14-m5-offgrid-fixed-pair-exclusion"
INPUT_SHA="9d621060e9dd55d86ef000a30380c8032a2908b65a360924f8d830b50517db27"
ROOTS=[Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(HERE.parent)).split(pathsep)]
parent=next(r/PACKET for r in ROOTS if (r/PACKET/"SHA256SUMS").is_file()
            and sha256((r/PACKET/"SHA256SUMS").read_bytes()).hexdigest()==INPUT_SHA)
for row in (parent/"SHA256SUMS").read_text().splitlines():
    digest,path=row.split(maxsplit=1)
    p=Path(path.removeprefix("*"));assert p.name==str(p)
    assert sha256((parent/p).read_bytes()).hexdigest()==digest
spec=spec_from_file_location("fixed_pair_replay",parent/"replay.py")
fixed=module_from_spec(spec)
spec.loader.exec_module(fixed)
b=fixed.b

EXPECTED={202751:(78096,26602,148349,110261,195805),
          202987:(145946,8380,188242,54428,86835)}
def run(p,want):
    roots,_=b.fixed_roots(p)
    rk,q3,q4,s1,s2,count=1,1,1,1,1,0
    for nodes in permutations(roots):
        count+=1
        a=nodes[0]
        h=a*b.inv(2,p)%p
        f=[0,-a,1]
        g=b.mul(f,[-h,1],p)
        assert len(g)==4 and b.ev(f,h,p) and not b.ev(g,h,p) and not b.primitive(g,a,p)
        B,L,T,dt=b.pencil(nodes,h,p)
        rk=rk*dt%p
        def lam(P):
            return b.ev(P,h,p)
        for j,d in ((3,3),(4,5)):
            hull=b.product(([-y,1] for y in nodes[:j]),p)
            P=[0]+hull
            assert all(b.primitive(P,y,p) for y in nodes[:j])
            A=fixed.polynomial_response(P,T,L,lam,p)
            C=fixed.polynomial_response([0]+P,T,L,lam,p)
            K=fixed.quotient_det(A,C,hull,d,p)
            if j==3:
                assert len(K)==1 and K[0],(p,nodes,K)
                q3=q3*K[0]%p
            else:
                assert len(K)==2 and K[1],(p,nodes,K)
                X,Y=-K[0]%p,K[1]
                q4=q4*Y%p
                Aq=[fixed.homogeneous(Ak,X,Y,2,p) for Ak in A]
                Q4=b.cleared_difference(nodes,(0,1,2,3),B,L,T,h,p)
                d1=fixed.fixed_resultant_4_1(Q4,Aq,p)
                assert d1,(p,nodes,K,Q4,Aq)
                s1=s1*d1%p
                Q5=b.cleared_difference(nodes,(0,1,2,4),B,L,T,h,p)
                d2=b.leading_sylvester(Q4,Q5,4,5,p)
                assert d2,(p,nodes,Q4,Q5)
                s2=s2*d2%p
    assert count==720 and (rk,q3,q4,s1,s2)==want
    print(f"{p}: {count} canonical systems, rank product {rk}, "
          f"quotient products {q3}/{q4}.",flush=True)
    print(f"  Homogeneous (4,1) product {s1}; canonical final (4,5) product {s2}.",flush=True)

if __name__=="__main__":
    for p,want in EXPECTED.items():
        run(p,want)
    print("Independent integer Bareiss and finite polynomial arithmetic agree"
          + (" with FLINT." if b.nmod_poly is not None else "."))
