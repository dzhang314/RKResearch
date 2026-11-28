"""Compare independently projected exact clock supports and the frozen gcd."""
from pathlib import Path
from flint import fmpq,fmpq_poly
from hashlib import sha256
import sys
def read(q):
    return fmpq_poly([fmpq(x) for x in Path(q).read_text().splitlines()])
a,b=map(read,sys.argv[1:3])
assert sorted((f.degree(),m) for f,m in a.factor()[1])==[(30,1),(276,1)]
assert sorted((f.degree(),m) for f,m in b.factor()[1])==[(16,1),(276,1)]
g=a.gcd(b);g/=g.leading_coefficient()
assert g.degree()==276 and [(f.degree(),m) for f,m in g.factor()[1]]==[(276,1)]
target=Path(__file__).resolve().parent/'physical.txt'
assert g==read(target)
print("Exact intersection is the one irreducible degree-276 factor:",sha256(target.read_bytes()).hexdigest())
