"""Check the literal Lean coefficients against the exact published factor."""
from pathlib import Path
import hashlib
from flint import fmpz_poly
here=Path(__file__).resolve().parent
phy=here.parent/"dirk11-thirteen-weighted-first-two-ghost-degree360/physical.txt"
whole=fmpz_poly([int(s) for s in phy.read_text().splitlines()])
content,fs=whole.factor()
assert content==1
p,=[p for p,e in fs if p.degree()==360 and e==1]
literal=here.parent.parent/"lean/RKCert/ReviewedNative/DIRK11D360Polynomial.lean"
coefs=[int(s.strip().rstrip(",")) for s in literal.read_text().split("#[\n",1)[1].split("\n]",1)[0].splitlines()]
assert len(coefs)==361 and coefs[-1]>0 and p==fmpz_poly(coefs)
h=hashlib.sha256(("\n".join(map(str,coefs))+"\n").encode()).hexdigest()
print("D360: 361 exact positive-primitive integer coefficients match the published factor, sha256",h)
