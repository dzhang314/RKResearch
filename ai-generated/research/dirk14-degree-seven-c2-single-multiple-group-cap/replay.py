"""Exact local primitive identities for one higher-multiplicity group."""
from pathlib import Path
from hashlib import sha256
from sympy import cancel, expand, symbols

r = Path(__file__).resolve().parents[1]
p = r / "dirk14-degree-seven-c2-two-anchor-single-overlap-cap" / "README.md"
assert sha256(p.read_bytes()).hexdigest() == "ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
s,x,w,d = symbols("s x w d")
assert expand(w*(s*d-s*s/2)-s*w*(d-s)-w*s*s/2) == 0
tap=x*x/(2*(x-s))
assert cancel(s*tap+x*(x-tap)-x*x/2) == 0
assert cancel((s-x)*tap+x*x/2) == 0
assert all(1+8-m<=6 for m in range(3,8))
assert 2*5+2==12<=13
print("Exact original same-clock defect input, first-singleton tap, and all-one scalar-square degree.")
