"""Compute only the exact E/G axis needed by the negative regular branch."""
import argparse,json
from functools import reduce
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from flint import fmpz_poly

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("source_checkout",type=Path)
p.add_argument("out",type=Path)
a=p.parse_args()
fn=a.source_checkout/"research/sdirk-eight-depth-nine-equal-other-scales-impossible/certify.py"
pin=sha256(fn.read_bytes()).hexdigest()
assert pin=="bd7823781f68ced7e195854e7d21cfc95ada62bd8dff504eb7ee4129784e23ae"
H=run_path(str(Path(__file__).with_name("bezout-resultant-columns.py")))
E,G,_=run_path(str(fn))["build"]()
assert E.degrees()==(5,8) and G.degrees()==(28,24)
C=E.context()
raw=H["univariate_in_u"](E.resultant(G,0))
A,B=H["cofactors"](E,G,raw)
common=reduce(lambda z,f:z.gcd(f),A+B,raw)
R=H["exact_quot"](raw,common)
A,B=[H["exact_quot"](f,common)for f in A],[H["exact_quot"](f,common)for f in B]
r=H["exact_quot"](R,fmpz_poly([-2,1])**9)
assert (R.degree(),r.degree())==(293,284)
assert H["mpoly"](C,A)*E+H["mpoly"](C,B)*G==H["mpoly"](C,[R])
assert sum(bool(x)for f in A+B for x in f)==9219
def pack(x):return [list(map(int,f))for f in x]
D=dict(source=pin,identities=[dict(tag="discriminant",E_cofactor=pack(A),F_cofactor=pack(B),
    R=list(map(int,R)))],E=pack(H["columns"](E)),G=pack(H["columns"](G)),guard_power=9,
    deflated_R=list(map(int,r)))
v=(json.dumps(D,sort_keys=True,separators=(",",":"))+"\n").encode()
a.out.write_bytes(v)
print("Exact E/G identity: 9219 coefficients, axis degrees 293/284;",len(v),"bytes",sha256(v).hexdigest())
